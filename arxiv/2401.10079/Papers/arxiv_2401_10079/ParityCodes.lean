module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac D. Smith, Hendrik Poulsen Nautrup,
   Hans J. Briegel, "Parity Quantum Computing as YZ-Plane Measurement-Based Quantum Computing",
   arXiv:2401.10079, https://arxiv.org/abs/2401.10079, DOI:
   https://doi.org/10.1103/PhysRevLett.132.220602. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_10079.GraphCodes

import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Parity Codes, Proposition 1, and Theorem 1

This module formalizes parity codes, CNOT parity encoding, measurement-based decoding, and the
first two main results of Isaac D. Smith, Hendrik Poulsen Nautrup, and Hans J. Briegel,
*Parity Quantum Computing as YZ-Plane Measurement-Based Quantum Computing* (`arXiv:2401.10079`):

* **Proposition 1 (`prop:parity_is_bipartite`, `main.tex:202-205`)**: Every parity code is local
  Clifford equivalent to a bipartite graph code with all data qubits contained in one partition.
* **Theorem 1 (`thm:parity_is_MBQC`, `main.tex:229-230`)**: Universal parity quantum computing with
  measurement-based decoding is repeated measurement-based quantum computation on that bipartite
  graph using only `YZ`-plane measurements, interleaved with local data-qubit rotations.

## Main definitions

* `Papers.«arxiv-2401.10079».ParitySpec`: parity-qubit constraint specification on `(V, I)`.
* `Papers.«arxiv-2401.10079».parityGraph`, `Papers.«arxiv-2401.10079».parityStabilizerGen`,
  `Papers.«arxiv-2401.10079».parityCode`, `Papers.«arxiv-2401.10079».parityEncodeMat`,
  `Papers.«arxiv-2401.10079».parityEncodedState`: parity code, CNOT encoding circuit
  (`main.tex:132`), and stabilizer generators (`main.tex:138`).
* `Papers.«arxiv-2401.10079».ParityLayer`, `Papers.«arxiv-2401.10079».parityDecodeOp`,
  `Papers.«arxiv-2401.10079».dataRotationOp`, `Papers.«arxiv-2401.10079».yzPlaneMeasureOp`,
  `Papers.«arxiv-2401.10079».parityComputationOp`, `Papers.«arxiv-2401.10079».repeatedYZMBQCOp`:
  multi-layer parity computation (`main.tex:148-157`) and repeated `YZ`-plane MBQC.

## Main results

* `Papers.«arxiv-2401.10079».proposition_parity_is_bipartite` (`prop:parity_is_bipartite`):
  every parity code is local Clifford equivalent to a bipartite graph code with data qubits `I`
  forming one partition.
* `Papers.«arxiv-2401.10079».parityEncodedState_eq_hadamard_graphState` (`eq:PQC_MBQC_equal`,
  `main.tex:211`): `|LHZ_ψ⟩ = H_{V \ I} |G_ψ⟩`.
* `Papers.«arxiv-2401.10079».parityDecodeOp_comp_hadamard` (`main.tex:221`):
  `D_dec(θ) H_{V \ I} = ⨂_{v ∈ V \ I} ⟨0_v| R_{X_v}(θ_v) = ⨂_{v ∈ V \ I} ⟨+_{θ_v, YZ}|`.
* `Papers.«arxiv-2401.10079».theorem_parity_is_MBQC` (`thm:parity_is_MBQC`, `main.tex:229-230`):
  multi-layer parity computation equals repeated `YZ`-plane MBQC on the bipartite graph
  `parityGraph S` interleaved with local data rotations, with deterministic outcome-conditioned
  `Z`-corrections (`Papers.«arxiv-2401.10079».yzMBQC_outcome_correction`).
-/

public section

noncomputable section

namespace Papers.arxiv_2401_10079

open Complex Finset Matrix InformationTheory.Coding
open scoped BigOperators

/-! ### 1. Arithmetic helpers -/

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide

private lemma zmod2_val_one : (1 : ZMod 2).val = 1 := rfl

private lemma zmod2_sum (f : ZMod 2 → ℂ) : ∑ b : ZMod 2, f b = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]

private lemma neg_one_pow_zmod2_add (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · simp
  · simp [zmod2_val_one]
  · simp [zmod2_val_one]
  · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp [h11, zmod2_val_one]

private lemma prod_neg_one_pow_zmod2 {α : Type*} (s : Finset α) (f : α → ZMod 2) :
    (∏ a ∈ s, (-1 : ℂ) ^ (f a).val) = (-1 : ℂ) ^ (∑ a ∈ s, f a).val := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat, neg_one_pow_zmod2_add, ih]

private lemma inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  rw [← mul_inv]
  congr 1
  exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)

private lemma half_sum_neg_one_pow_zmod2 (a : ZMod 2) :
    (2 : ℂ)⁻¹ * ∑ b : ZMod 2, (-1 : ℂ) ^ (a * b).val = if a = 0 then 1 else 0 := by
  rw [zmod2_sum]
  rcases zmod2_cases a with rfl | rfl
  · simp only [zero_mul, ZMod.val_zero, pow_zero, ↓reduceIte]; norm_num
  · have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp only [one_mul, ZMod.val_zero, pow_zero, zmod2_val_one, pow_one, h10, ↓reduceIte]
    ring

/-! ### 2. Parity-code specification, bipartite graph, and stabilizer code -/

/-- A parity code specification on finite qubit set `V` with data qubits `I`: each parity qubit
`p ∈ V \ I` encodes the parity of a subset `targets p ⊆ I` of data qubits (`main.tex:128-140`). -/
@[ext]
structure ParitySpec (V : Type*) (I : Finset V) where
  /-- Data qubits whose parity is encoded on each parity qubit `p ∈ V \ I`. -/
  targets : {p : V // p ∉ I} → Finset V
  /-- Every target qubit is a data qubit in `I`. -/
  targets_subset : ∀ p, targets p ⊆ I

/-- The bipartite graph associated with a parity code specification `S`: edges connect each parity
qubit `p ∈ V \ I` to its data qubits `i ∈ S.targets p` (`prop:parity_is_bipartite`,
`main.tex:204-205`). -/
def parityGraph {V : Type*} {I : Finset V} (S : ParitySpec V I) : SimpleGraph V where
  Adj u v := (∃ hu : u ∉ I, v ∈ S.targets ⟨u, hu⟩) ∨ (∃ hv : v ∉ I, u ∈ S.targets ⟨v, hv⟩)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨hu, hm⟩ | ⟨hu, hm⟩ <;> exact hu (S.targets_subset ⟨u, hu⟩ hm)⟩

/-- Adjacency characterization from a parity qubit `p ∉ I` in `parityGraph S`. -/
theorem parityGraph_adj_of_notMem {V : Type*} {I : Finset V} (S : ParitySpec V I)
    (p : {v : V // v ∉ I}) (q : V) :
    (parityGraph S).Adj p.1 q ↔ q ∈ S.targets p := by
  constructor
  · rintro (⟨_, hq⟩ | ⟨hq, hp⟩)
    · exact hq
    · exact (p.2 (S.targets_subset ⟨q, hq⟩ hp)).elim
  · intro hq
    exact Or.inl ⟨p.2, hq⟩

/-- `parityGraph S` is bipartite with data qubits `I` forming one partition and parity qubits `Iᶜ`
forming the other (`prop:parity_is_bipartite`, `main.tex:202-205`). -/
theorem isBipartiteWith_parityGraph {V : Type*} {I : Finset V} (S : ParitySpec V I) :
    (parityGraph S).IsBipartiteWith (I : Set V) (I : Set V)ᶜ := by
  refine ⟨disjoint_compl_right, fun u v hadj ↦ ?_⟩
  rcases hadj with ⟨hu, hv⟩ | ⟨hv, hu⟩
  · exact Or.inr ⟨hu, S.targets_subset ⟨u, hu⟩ hv⟩
  · exact Or.inl ⟨S.targets_subset ⟨v, hv⟩ hu, hv⟩

/-- Data qubits `I` form an independent set in `parityGraph S`. -/
theorem isIndepSet_parityGraph_data {V : Type*} {I : Finset V} (S : ParitySpec V I) :
    (parityGraph S).IsIndepSet (I : Set V) :=
  ((isBipartiteWith_compl_iff _ _).mp (isBipartiteWith_parityGraph S)).1

/-- Parity stabilizer generator `K'_p = Z_p ⊗ ⨂_{i ∈ S_p} Z_i` for a parity qubit `p ∈ V \ I`
(`main.tex:138`). -/
def parityStabilizerGen {V : Type*} [DecidableEq V] {I : Finset V} (S : ParitySpec V I)
    (p : {v : V // v ∉ I}) : PauliOp V :=
  PauliOp.pauliZ fun q ↦ if q = p.1 ∨ q ∈ S.targets p then 1 else 0

private theorem phase_and_xVec_of_mem_parityClosure {V : Type*} [Fintype V] [DecidableEq V]
    {I : Finset V} (S : ParitySpec V I) {P : PauliOp V}
    (hP : P ∈ Subgroup.closure (Set.range (parityStabilizerGen S))) :
    P.phase = 0 ∧ P.xVec = 0 := by
  refine Subgroup.closure_induction (p := fun Q _ ↦ Q.phase = 0 ∧ Q.xVec = 0)
    (fun Q hQ ↦ ?_) ⟨rfl, rfl⟩
    (fun Q R _ _ hQ hR ↦ ?_) (fun Q _ hQ ↦ ?_) hP
  · rcases hQ with ⟨p, rfl⟩
    exact ⟨PauliOp.phase_pauliZ _, PauliOp.xVec_pauliZ _⟩
  · refine ⟨?_, ?_⟩
    · simp [PauliOp.phase_mul, hQ.1, hR.1, hR.2]
    · simp [PauliOp.xVec_mul, hQ.2, hR.2]
  · refine ⟨?_, ?_⟩
    · simp [PauliOp.phase_inv, hQ.1, hQ.2]
    · simp [PauliOp.xVec_inv, hQ.2]

/-- The parity stabilizer code on `V` generated by `{K'_p | p ∈ V \ I}` (`main.tex:136-140`). -/
def parityCode {V : Type*} [Fintype V] [DecidableEq V] {I : Finset V} (S : ParitySpec V I) :
    StabilizerCode V where
  stabilizer := Subgroup.closure (Set.range (parityStabilizerGen S))
  comm_stabilizer := fun P Q hP hQ ↦ by
    have hPx := (phase_and_xVec_of_mem_parityClosure S hP).2
    have hQx := (phase_and_xVec_of_mem_parityClosure S hQ).2
    rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    simp [PauliOp.symplecticVec_apply, hPx, hQx]
  negOne_notMem := fun h ↦ by
    have hph := (phase_and_xVec_of_mem_parityClosure S h).1
    rw [PauliOp.phase_negOne] at hph
    revert hph; decide

/-- Each generator `K'_p` belongs to `(parityCode S).stabilizer`. -/
theorem parityStabilizerGen_mem {V : Type*} [Fintype V] [DecidableEq V] {I : Finset V}
    (S : ParitySpec V I) (p : {v : V // v ∉ I}) :
    parityStabilizerGen S p ∈ (parityCode S).stabilizer :=
  Subgroup.subset_closure ⟨p, rfl⟩

/-! ### 3. Parity encoding circuit `U_enc` and encoded state `|LHZ_ψ⟩` (`main.tex:130-134`) -/

/-- The finite set of data-to-parity CNOT control-target pairs `(i, p)` with `p ∉ I` and
`i ∈ S.targets p`. -/
def parityCNOTPairs {V : Type*} [Fintype V] [DecidableEq V] {I : Finset V} (S : ParitySpec V I) :
    Finset (V × V) :=
  Finset.univ.biUnion fun p : {v : V // v ∉ I} ↦ (S.targets p).map ⟨fun i ↦ (i, p.1),
    fun _ _ h ↦ (Prod.mk.inj h).1⟩

private theorem mem_parityCNOTPairs_iff {V : Type*} [Fintype V] [DecidableEq V] {I : Finset V}
    (S : ParitySpec V I) (e : V × V) :
    e ∈ parityCNOTPairs S ↔ ∃ (p : {v : V // v ∉ I}) (i : V), i ∈ S.targets p ∧ (i, p.1) = e := by
  simp only [parityCNOTPairs, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_map, true_and]
  rfl

private theorem cnotMat_comm_data_parity {V : Type*} [Fintype V] [DecidableEq V] {I : Finset V}
    {c₁ t₁ c₂ t₂ : V} (hc₁ : c₁ ∈ I) (ht₁ : t₁ ∉ I) (hc₂ : c₂ ∈ I) (ht₂ : t₂ ∉ I) :
    Commute (cnotMat c₁ t₁) (cnotMat c₂ t₂) := by
  have hneq1 : c₁ ≠ t₂ := fun h ↦ ht₂ (h ▸ hc₁)
  have hneq2 : c₂ ≠ t₁ := fun h ↦ ht₁ (h ▸ hc₂)
  have hneq11 : c₁ ≠ t₁ := fun h ↦ ht₁ (h ▸ hc₁)
  have hneq22 : c₂ ≠ t₂ := fun h ↦ ht₂ (h ▸ hc₂)
  rw [Commute, SemiconjBy]
  ext u v
  simp only [Matrix.mul_apply, cnotMat_apply]
  have h1 :
      (∑ w : V → ZMod 2,
        (if u = Function.update w t₁ (w t₁ + w c₁) then (1 : ℂ) else 0) *
          if w = Function.update v t₂ (v t₂ + v c₂) then 1 else 0) =
        if u = Function.update (Function.update v t₂ (v t₂ + v c₂)) t₁
          ((Function.update v t₂ (v t₂ + v c₂)) t₁ + (Function.update v t₂ (v t₂ + v c₂)) c₁)
        then 1 else 0 := by
    rw [Finset.sum_eq_single (Function.update v t₂ (v t₂ + v c₂))]
    · simp
    · intro w _ hw; simp [hw]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have h2 :
      (∑ w : V → ZMod 2,
        (if u = Function.update w t₂ (w t₂ + w c₂) then (1 : ℂ) else 0) *
          if w = Function.update v t₁ (v t₁ + v c₁) then 1 else 0) =
        if u = Function.update (Function.update v t₁ (v t₁ + v c₁)) t₂
          ((Function.update v t₁ (v t₁ + v c₁)) t₂ + (Function.update v t₁ (v t₁ + v c₁)) c₂)
        then 1 else 0 := by
    rw [Finset.sum_eq_single (Function.update v t₁ (v t₁ + v c₁))]
    · simp
    · intro w _ hw; simp [hw]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [h1, h2]
  have heq :
      Function.update (Function.update v t₂ (v t₂ + v c₂)) t₁
          ((Function.update v t₂ (v t₂ + v c₂)) t₁ + (Function.update v t₂ (v t₂ + v c₂)) c₁) =
        Function.update (Function.update v t₁ (v t₁ + v c₁)) t₂
          ((Function.update v t₁ (v t₁ + v c₁)) t₂ + (Function.update v t₁ (v t₁ + v c₁)) c₂) := by
    ext q
    by_cases ht : t₁ = t₂
    · subst ht
      by_cases hq : q = t₁
      · subst hq
        simp only [Function.update_self, Function.update_of_ne hneq11, Function.update_of_ne hneq22]
        ring
      · simp [Function.update_of_ne hq]
    · by_cases hq1 : q = t₁
      · subst hq1
        simp [Function.update_self, Function.update_of_ne ht, Function.update_of_ne hneq1]
      · by_cases hq2 : q = t₂
        · subst hq2
          simp [Function.update_self, Function.update_of_ne (Ne.symm ht),
            Function.update_of_ne hneq2]
        · simp [Function.update_of_ne hq1, Function.update_of_ne hq2]
  rw [heq]

/-- Parity encoding unitary `U_enc = ∏_{(c, t) ∈ C} CNOT_{c, t}` (`main.tex:132`). -/
def parityEncodeMat {V : Type*} [Fintype V] [DecidableEq V] {I : Finset V} (S : ParitySpec V I) :
    Matrix (V → ZMod 2) (V → ZMod 2) ℂ :=
  (parityCNOTPairs S).noncommProd (fun e ↦ cnotMat e.1 e.2) fun a ha b hb _ ↦ by
    rw [Finset.mem_coe, mem_parityCNOTPairs_iff] at ha hb
    rcases ha with ⟨p₁, i₁, hi₁, rfl⟩
    rcases hb with ⟨p₂, i₂, hi₂, rfl⟩
    exact cnotMat_comm_data_parity (S.targets_subset p₁ hi₁) p₁.2 (S.targets_subset p₂ hi₂) p₂.2

private theorem noncommProd_cnotMat_apply {V : Type*} [Fintype V] [DecidableEq V] {I : Finset V}
    (E : Finset (V × V)) (hE : ∀ e ∈ E, e.1 ∈ I ∧ e.2 ∉ I)
    (hcomm : (E : Set (V × V)).Pairwise fun a b ↦ Commute (cnotMat a.1 a.2) (cnotMat b.1 b.2))
    (u v : V → ZMod 2) :
    E.noncommProd (fun e ↦ cnotMat e.1 e.2) hcomm u v =
      if u = fun q ↦ v q + ∑ e ∈ E.filter (fun e ↦ e.2 = q), v e.1 then 1 else 0 := by
  induction E using Finset.induction generalizing u v with
  | empty =>
    simp [Matrix.one_apply]
  | insert a s has ih =>
    have ha : a.1 ∈ I ∧ a.2 ∉ I := hE a (Finset.mem_insert_self a s)
    have hs : ∀ e ∈ s, e.1 ∈ I ∧ e.2 ∉ I := fun e he ↦ hE e (Finset.mem_insert_of_mem he)
    have hcomm_s :
        (s : Set (V × V)).Pairwise fun x y ↦ Commute (cnotMat x.1 x.2) (cnotMat y.1 y.2) :=
      hcomm.mono (Finset.subset_insert a s)
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ has, Matrix.mul_apply]
    have hsingle :
        (∑ w : V → ZMod 2,
          cnotMat a.1 a.2 u w * s.noncommProd (fun e ↦ cnotMat e.1 e.2) hcomm_s w v) =
          cnotMat a.1 a.2 u (fun q ↦ v q + ∑ e ∈ s.filter (fun e ↦ e.2 = q), v e.1) *
            s.noncommProd (fun e ↦ cnotMat e.1 e.2) hcomm_s
              (fun q ↦ v q + ∑ e ∈ s.filter (fun e ↦ e.2 = q), v e.1) v := by
      refine Finset.sum_eq_single (fun q ↦ v q + ∑ e ∈ s.filter (fun e ↦ e.2 = q), v e.1)
        (fun w _ hw ↦ by
          rw [ih hs hcomm_s w v, ite_eq_right_iff.mpr (fun h ↦ (hw h).elim), mul_zero])
        (fun h ↦ (h (Finset.mem_univ _)).elim)
    rw [hsingle, ih hs hcomm_s _ v, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), mul_one,
      cnotMat_apply]
    have ha1_no_target : s.filter (fun e ↦ e.2 = a.1) = ∅ := by
      ext e
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro he heq
      exact (hs e he).2 (heq ▸ ha.1)
    have hfun :
        Function.update (fun q ↦ v q + ∑ e ∈ s.filter (fun e ↦ e.2 = q), v e.1) a.2
            ((v a.2 + ∑ e ∈ s.filter (fun e ↦ e.2 = a.2), v e.1) +
              (v a.1 + ∑ e ∈ s.filter (fun e ↦ e.2 = a.1), v e.1)) =
          fun q ↦ v q + ∑ e ∈ (insert a s).filter (fun e ↦ e.2 = q), v e.1 := by
      ext q
      rw [ha1_no_target, Finset.sum_empty, add_zero]
      by_cases hq : q = a.2
      · subst hq
        rw [Function.update_self, Finset.filter_insert, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
          Finset.sum_insert (fun h ↦ has (Finset.mem_filter.mp h).1)]
        ring
      · rw [Function.update_of_ne hq, Finset.filter_insert,
          ite_eq_right_iff.mpr (fun h ↦ (hq h.symm).elim)]
    rw [hfun]

/-- Entry evaluation of `parityEncodeMat S`. -/
theorem parityEncodeMat_apply {V : Type*} [Fintype V] [DecidableEq V] {I : Finset V}
    (S : ParitySpec V I) (u v : V → ZMod 2) :
    parityEncodeMat S u v =
      if u = fun q ↦ if h : q ∈ I then v q else v q + ∑ i ∈ S.targets ⟨q, h⟩, v i
      then 1 else 0 := by
  have hE : ∀ e ∈ parityCNOTPairs S, e.1 ∈ I ∧ e.2 ∉ I := by
    intro e he
    rw [mem_parityCNOTPairs_iff] at he
    rcases he with ⟨p, i, hi, rfl⟩
    exact ⟨S.targets_subset p hi, p.2⟩
  rw [parityEncodeMat]
  refine (noncommProd_cnotMat_apply (parityCNOTPairs S) hE _ u v).trans ?_
  have hfun :
      (fun q ↦ v q + ∑ e ∈ (parityCNOTPairs S).filter (fun e ↦ e.2 = q), v e.1) =
        fun q ↦ if h : q ∈ I then v q else v q + ∑ i ∈ S.targets ⟨q, h⟩, v i := by
    ext q
    by_cases hq : q ∈ I
    · simp only [hq, ↓reduceDIte]
      have hempty : (parityCNOTPairs S).filter (fun e ↦ e.2 = q) = ∅ := by
        ext e
        simp only [Finset.mem_filter, mem_parityCNOTPairs_iff, Finset.notMem_empty, iff_false,
          not_and]
        rintro ⟨p, i, _, rfl⟩ heq
        dsimp only at heq
        exact p.2 (heq ▸ hq)
      rw [hempty, Finset.sum_empty, add_zero]
    · simp only [hq, ↓reduceDIte]
      congr 1
      refine Finset.sum_nbij (fun e ↦ e.1) ?_ ?_ ?_ ?_
      · intro e he
        rw [Finset.mem_filter, mem_parityCNOTPairs_iff] at he
        rcases he with ⟨⟨p, i, hi, rfl⟩, hpq⟩
        have hp : p = ⟨q, hq⟩ := Subtype.ext hpq
        simpa [hp] using hi
      · intro a ha b hb hab
        have ha2 : a.2 = q := (Finset.mem_filter.mp ha).2
        have hb2 : b.2 = q := (Finset.mem_filter.mp hb).2
        exact Prod.ext hab (ha2.trans hb2.symm)
      · intro i hi
        refine ⟨(i, q), Finset.mem_coe.mpr ?_, rfl⟩
        rw [Finset.mem_filter, mem_parityCNOTPairs_iff]
        exact ⟨⟨⟨q, hq⟩, i, hi, rfl⟩, rfl⟩
      · intro _ _; rfl
  rw [hfun]

/-- Input state `|ψ⟩_I ⊗ |0⟩^{⊗ N}` initialized with all parity qubits in `|0⟩`. -/
def initZeroCompl {V : Type*} [Fintype V] [DecidableEq V] (I : Finset V)
    (ψ : QubitHilbert {v : V // v ∈ I}) : QubitHilbert V :=
  WithLp.toLp 2 fun v ↦ if ∀ q ∉ I, v q = 0 then ψ.ofLp (fun i ↦ v i.1) else 0

/-- Coordinate evaluation of `initZeroCompl`. -/
theorem initZeroCompl_apply {V : Type*} [Fintype V] [DecidableEq V] (I : Finset V)
    (ψ : QubitHilbert {v : V // v ∈ I}) (v : V → ZMod 2) :
    (initZeroCompl I ψ).ofLp v = if ∀ q ∉ I, v q = 0 then ψ.ofLp (fun i ↦ v i.1) else 0 := by
  rfl

/-- Parity-encoded state `|LHZ_ψ⟩ = U_enc (|ψ⟩_I ⊗ |0⟩^{⊗ N})` (`main.tex:132`). -/
def parityEncodedState {V : Type*} [Fintype V] [DecidableEq V] {I : Finset V}
    (S : ParitySpec V I) (ψ : QubitHilbert {v : V // v ∈ I}) : QubitHilbert V :=
  Matrix.toEuclideanLin (parityEncodeMat S) (initZeroCompl I ψ)

/-- Explicit computational-basis amplitude of `|LHZ_ψ⟩`: nonvanishing precisely on bitstrings
satisfying the parity constraints `u_p = ∑_{i ∈ S_p} u_i`. -/
theorem parityEncodedState_apply {V : Type*} [Fintype V] [DecidableEq V] {I : Finset V}
    (S : ParitySpec V I) (ψ : QubitHilbert {v : V // v ∈ I}) (u : V → ZMod 2) :
    (parityEncodedState S ψ).ofLp u =
      if ∀ (q : V) (hq : q ∉ I), u q = ∑ i ∈ S.targets ⟨q, hq⟩, u i
      then ψ.ofLp (fun i ↦ u i.1) else 0 := by
  rw [parityEncodedState, toEuclideanLin_apply]
  let v₀ : V → ZMod 2 := fun q ↦ if q ∈ I then u q else 0
  have hsingle :
      (∑ v : V → ZMod 2, parityEncodeMat S u v * (initZeroCompl I ψ).ofLp v) =
        parityEncodeMat S u v₀ * (initZeroCompl I ψ).ofLp v₀ := by
    refine Finset.sum_eq_single v₀ (fun v _ hv ↦ ?_) (fun h ↦ (h (Finset.mem_univ v₀)).elim)
    by_cases h0 : ∀ q ∉ I, v q = 0
    · have hne : u ≠ fun q ↦ if h : q ∈ I then v q else v q + ∑ i ∈ S.targets ⟨q, h⟩, v i := by
        intro heq
        apply hv
        ext q
        by_cases hq : q ∈ I
        · have := congrFun heq q
          simp only [v₀, hq, ↓reduceIte, ↓reduceDIte] at this ⊢
          exact this.symm
        · simp [v₀, hq, h0 q hq]
      rw [parityEncodeMat_apply, ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), zero_mul]
    · rw [initZeroCompl_apply, ite_eq_right_iff.mpr (fun h ↦ (h0 h).elim), mul_zero]
  rw [hsingle, parityEncodeMat_apply]
  have hv₀_zero : ∀ q ∉ I, v₀ q = 0 := fun q hq ↦ by simp [v₀, hq]
  have hv₀_init : (initZeroCompl I ψ).ofLp v₀ = ψ.ofLp (fun i ↦ u i.1) := by
    rw [initZeroCompl_apply, ite_eq_left_iff.mpr (fun h ↦ (h hv₀_zero).elim)]
    exact congrArg ψ.ofLp (funext fun i ↦ by simp [v₀, i.2])
  rw [hv₀_init]
  have heq_iff :
      (u = fun q ↦ if h : q ∈ I then v₀ q else v₀ q + ∑ i ∈ S.targets ⟨q, h⟩, v₀ i) ↔
        ∀ (q : V) (hq : q ∉ I), u q = ∑ i ∈ S.targets ⟨q, hq⟩, u i := by
    constructor
    · intro heq q hq
      have hp := congrFun heq q
      have hv₀q : v₀ q = 0 := by simp [v₀, hq]
      simp only [hq, ↓reduceDIte, hv₀q, zero_add] at hp
      rw [hp]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [v₀, S.targets_subset ⟨q, hq⟩ hi]
    · intro hall
      ext q
      by_cases hq : q ∈ I
      · simp [v₀, hq]
      · have hv₀q : v₀ q = 0 := by simp [v₀, hq]
        simp only [hq, ↓reduceDIte, hv₀q, zero_add]
        rw [hall q hq]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [v₀, S.targets_subset ⟨q, hq⟩ hi]
  by_cases hcond : ∀ (q : V) (hq : q ∉ I), u q = ∑ i ∈ S.targets ⟨q, hq⟩, u i
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h (heq_iff.mpr hcond)).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h hcond).elim), one_mul]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hcond (heq_iff.mp h)).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hcond h).elim), zero_mul]

/-- Every parity-encoded state `|LHZ_ψ⟩` lies in `(parityCode S).codeSubspace` (`main.tex:136`). -/
theorem parityEncodedState_mem_codeSubspace {V : Type*} [Fintype V] [DecidableEq V] {I : Finset V}
    (S : ParitySpec V I) (ψ : QubitHilbert {v : V // v ∈ I}) :
    parityEncodedState S ψ ∈ (parityCode S).codeSubspace := by
  rw [StabilizerCode.mem_codeSubspace_iff]
  intro P hP
  refine Subgroup.closure_induction (p := fun Q _ ↦ Q.toLin (parityEncodedState S ψ) =
      parityEncodedState S ψ) (fun Q hQ ↦ ?_) (by simp)
    (fun Q R _ _ hQ hR ↦ by rw [PauliOp.toLin_mul, LinearMap.comp_apply, hR, hQ])
    (fun Q _ hQ ↦ by
      have h1 : (Q⁻¹ * Q).toLin (parityEncodedState S ψ) = parityEncodedState S ψ := by simp
      rw [PauliOp.toLin_mul, LinearMap.comp_apply, hQ] at h1
      exact h1) hP
  rcases hQ with ⟨p, rfl⟩
  ext u
  rw [PauliOp.toLin_def, toEuclideanLin_apply]
  have hsingle :
      (∑ v : V → ZMod 2, (parityStabilizerGen S p).toMatrix u v *
          (parityEncodedState S ψ).ofLp v) =
        (parityStabilizerGen S p).toMatrix u u * (parityEncodedState S ψ).ofLp u := by
    refine Finset.sum_eq_single u (fun v _ hv ↦ ?_) (fun h ↦ (h (Finset.mem_univ u)).elim)
    simp [parityStabilizerGen, hv.symm]
  rw [hsingle, parityEncodedState_apply]
  by_cases hcond : ∀ (q : V) (hq : q ∉ I), u q = ∑ i ∈ S.targets ⟨q, hq⟩, u i
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hcond).elim)]
    suffices hdiag : (parityStabilizerGen S p).toMatrix u u = 1 by rw [hdiag, one_mul]
    simp only [parityStabilizerGen, PauliOp.toMatrix_apply, PauliOp.xVec_pauliZ, add_zero,
      ↓reduceIte, PauliOp.phase_pauliZ, ZMod.val_zero, pow_zero, one_mul, PauliOp.zVec_pauliZ]
    rw [prod_neg_one_pow_zmod2]
    have hsum_zero :
        (∑ q : V, (if q = p.1 ∨ q ∈ S.targets p then (1 : ZMod 2) else 0) * u q) = 0 := by
      have hsplit :
          (∑ q : V, (if q = p.1 ∨ q ∈ S.targets p then (1 : ZMod 2) else 0) * u q) =
            u p.1 + ∑ i ∈ S.targets p, u i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p.1)]
        have hp_term :
            (if p.1 = p.1 ∨ p.1 ∈ S.targets p then (1 : ZMod 2) else 0) * u p.1 = u p.1 := by
          simp
        rw [hp_term]
        congr 1
        have hsub : S.targets p ⊆ Finset.univ.erase p.1 := by
          intro i hi
          rw [Finset.mem_erase]
          exact ⟨fun heq ↦ p.2 (heq ▸ S.targets_subset p hi), Finset.mem_univ i⟩
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun i hi ↦ by simp [hi]
        · intro q hq hqnot
          have hqne : q ≠ p.1 := (Finset.mem_erase.mp hq).1
          simp [hqne, hqnot]
      rw [hsplit, hcond p.1 p.2, zmod2_add_self]
    rw [hsum_zero, ZMod.val_zero, pow_zero]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hcond h).elim), mul_zero]

/-! ### 4. Proposition 1: Parity codes are local Clifford equivalent to bipartite graph codes -/

/-- Conjugating each parity stabilizer generator `K'_p` by `H_{V \ I}` produces the corresponding
graph-code stabilizer generator `K_p` of `parityGraph S` (`main.tex:204-205`). -/
theorem hadamardCompl_conj_parityStabilizerGen {V : Type*} [Fintype V] [DecidableEq V]
    {I : Finset V} (S : ParitySpec V I) (p : {v : V // v ∉ I}) :
    hadamardOnMat Iᶜ * (parityStabilizerGen S p).toMatrix * (hadamardOnMat Iᶜ)ᴴ =
      (graphStabilizerGen (parityGraph S) I p).toMatrix := by
  classical
  rw [parityStabilizerGen, hadamardOnMat_conj_pauliZ]
  congr 1
  ext q
  · simp [graphStabilizerGen_phase]
  · simp only [Finset.mem_compl, graphStabilizerGen_xVec]
    by_cases hqI : q ∈ I
    · have hne : q ≠ p.1 := fun h ↦ p.2 (h ▸ hqI)
      simp [hqI, hne]
    · by_cases hqp : q = p.1
      · simp [hqp, p.2]
      · have hnot : q ∉ S.targets p := fun h ↦ hqI (S.targets_subset p h)
        simp [hqI, hqp, hnot]
  · simp only [Finset.mem_compl, graphStabilizerGen_zVec, parityGraph_adj_of_notMem]
    by_cases hqI : q ∈ I
    · have hne : q ≠ p.1 := fun h ↦ p.2 (h ▸ hqI)
      simp [hqI, hne]
    · have hnot : q ∉ S.targets p := fun h ↦ hqI (S.targets_subset p h)
      simp [hqI, hnot]

/-- **Proposition 1 (`prop:parity_is_bipartite`, `main.tex:202-205`)**: Every parity code
`parityCode S` on `(V, I)` is local Clifford equivalent (via Hadamards on all parity qubits `V \ I`)
to the bipartite graph code `graphCode (parityGraph S) I`, where all data qubits `I` form one
partition. -/
theorem proposition_parity_is_bipartite {V : Type*} [Fintype V] [DecidableEq V] {I : Finset V}
    (S : ParitySpec V I) :
    (parityGraph S).IsBipartiteWith (I : Set V) (I : Set V)ᶜ ∧
      IsLocalCliffordEquiv (parityCode S) (graphCode (parityGraph S) I) := by
  refine ⟨isBipartiteWith_parityGraph S, (isLocalCliffordEquiv_iff _ _).mpr ?_⟩
  refine ⟨fun q ↦ if q ∈ Iᶜ then hadamardMat else 1, ?_, ?_⟩
  · intro q
    by_cases hq : q ∈ Iᶜ
    · simpa [hq] using isSingleQubitClifford_hadamard
    · simpa [hq] using isSingleQubitClifford_one
  · rw [← hadamardOnMat_eq_localProductMat, graphCode_stabilizer_eq]
    change (fun P : PauliOp V ↦ hadamardOnMat Iᶜ * P.toMatrix * (hadamardOnMat Iᶜ)ᴴ) ''
        (Subgroup.closure (Set.range (parityStabilizerGen S)) : Set (PauliOp V)) =
      PauliOp.toMatrix ''
        (Subgroup.closure (Set.range (graphStabilizerGen (parityGraph S) I)) : Set (PauliOp V))
    have hU_mul : ∀ A B : Matrix (V → ZMod 2) (V → ZMod 2) ℂ,
        hadamardOnMat Iᶜ * (A * B) * (hadamardOnMat Iᶜ)ᴴ =
          (hadamardOnMat Iᶜ * A * (hadamardOnMat Iᶜ)ᴴ) *
            (hadamardOnMat Iᶜ * B * (hadamardOnMat Iᶜ)ᴴ) := by
      intro A B
      simp only [hadamardOnMat_conjTranspose, Matrix.mul_assoc]
      have h1 : hadamardOnMat Iᶜ * (hadamardOnMat Iᶜ * (B * hadamardOnMat Iᶜ)) =
          B * hadamardOnMat Iᶜ := by
        rw [← Matrix.mul_assoc (hadamardOnMat Iᶜ), hadamardOnMat_mul_self, Matrix.one_mul]
      rw [h1]
    have hU_one : hadamardOnMat Iᶜ * (1 : Matrix (V → ZMod 2) (V → ZMod 2) ℂ) *
        (hadamardOnMat Iᶜ)ᴴ = 1 := by
      rw [Matrix.mul_one, hadamardOnMat_conjTranspose, hadamardOnMat_mul_self]
    ext M
    constructor
    · rintro ⟨P, hP, rfl⟩
      refine Subgroup.closure_induction
        (p := fun R _ ↦ ∃ Q ∈ Subgroup.closure (Set.range (graphStabilizerGen (parityGraph S) I)),
          hadamardOnMat Iᶜ * R.toMatrix * (hadamardOnMat Iᶜ)ᴴ = Q.toMatrix)
        (fun R hR ↦ ?_) ⟨1, Subgroup.one_mem _, by rw [PauliOp.toMatrix_one, hU_one]⟩
        (fun R₁ R₂ _ _ ⟨Q₁, hQ₁, h1⟩ ⟨Q₂, hQ₂, h2⟩ ↦
          ⟨Q₁ * Q₂, Subgroup.mul_mem _ hQ₁ hQ₂, by
            rw [PauliOp.toMatrix_mul, PauliOp.toMatrix_mul, hU_mul, h1, h2]⟩)
        (fun R hR ⟨Q, hQ, h1⟩ ↦ by
          have hRinv : R⁻¹ = R := (parityCode S).inv_eq_self hR
          exact ⟨Q, hQ, by rw [hRinv, h1]⟩) hP |> fun ⟨Q, hQ, hQM⟩ ↦ ⟨Q, hQ, hQM.symm⟩
      rcases hR with ⟨p, rfl⟩
      exact ⟨graphStabilizerGen (parityGraph S) I p, Subgroup.subset_closure ⟨p, rfl⟩,
        hadamardCompl_conj_parityStabilizerGen S p⟩
    · rintro ⟨Q, hQ, rfl⟩
      refine Subgroup.closure_induction
        (p := fun R _ ↦ ∃ P ∈ Subgroup.closure (Set.range (parityStabilizerGen S)),
          hadamardOnMat Iᶜ * P.toMatrix * (hadamardOnMat Iᶜ)ᴴ = R.toMatrix)
        (fun R hR ↦ ?_) ⟨1, Subgroup.one_mem _, by rw [PauliOp.toMatrix_one, hU_one]⟩
        (fun R₁ R₂ _ _ ⟨P₁, hP₁, h1⟩ ⟨P₂, hP₂, h2⟩ ↦
          ⟨P₁ * P₂, Subgroup.mul_mem _ hP₁ hP₂, by
            rw [PauliOp.toMatrix_mul, PauliOp.toMatrix_mul, hU_mul, h1, h2]⟩)
        (fun R hR ⟨P, hP, h1⟩ ↦ by
          have hR' : R ∈ (graphCode (parityGraph S) I).stabilizer := by
            rw [graphCode_stabilizer_eq]; exact hR
          have hRinv : R⁻¹ = R := (graphCode (parityGraph S) I).inv_eq_self hR'
          exact ⟨P, hP, by rw [hRinv, h1]⟩) hQ
      rcases hR with ⟨p, rfl⟩
      exact ⟨parityStabilizerGen S p, Subgroup.subset_closure ⟨p, rfl⟩,
        hadamardCompl_conj_parityStabilizerGen S p⟩

/-! ### 5. Eq. (6)-(9) and Theorem 1: Parity quantum computing as repeated YZ-plane MBQC -/

private theorem parityGraph_edgePhase_prod {V : Type*} [Fintype V] [DecidableEq V] {I : Finset V}
    (S : ParitySpec V I) [DecidableRel (parityGraph S).Adj] (u : V → ZMod 2) :
    (∏ e ∈ (withoutInputEdges (parityGraph S) (I : Set V)).edgeFinset, edgePhase u e) =
      ∏ p : {v : V // v ∉ I}, (-1 : ℂ) ^ (u p.1 * ∑ i ∈ S.targets p, u i).val := by
  have hedge_eq :
      (withoutInputEdges (parityGraph S) (I : Set V)).edgeFinset = (parityGraph S).edgeFinset := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset]
    rw [withoutInputEdges_eq_self (isIndepSet_parityGraph_data S)]
  rw [hedge_eq]
  have hbij :
      (∏ e ∈ (parityGraph S).edgeFinset, edgePhase u e) =
        ∏ p : {v : V // v ∉ I}, ∏ i ∈ S.targets p, (-1 : ℂ) ^ (u p.1 * u i).val := by
    rw [← Finset.prod_sigma (f := fun pi : Σ p : {v : V // v ∉ I}, V ↦
      (-1 : ℂ) ^ (u pi.1.1 * u pi.2).val)]
    refine (Finset.prod_nbij (fun pi : Σ p : {v : V // v ∉ I}, V ↦ s(pi.1.1, pi.2))
      ?_ ?_ ?_ ?_).symm
    · intro pi hpi
      rw [SimpleGraph.mem_edgeFinset]
      change (parityGraph S).Adj pi.1.1 pi.2
      rw [parityGraph_adj_of_notMem]
      exact (Finset.mem_sigma.mp hpi).2
    · intro a ha b hb heq
      have haI : a.2 ∈ I := S.targets_subset a.1 (Finset.mem_sigma.mp ha).2
      have hbI : b.2 ∈ I := S.targets_subset b.1 (Finset.mem_sigma.mp hb).2
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · have hp : a.1 = b.1 := Subtype.ext h1
        cases a; cases b; cases hp; subst h2; rfl
      · exact (a.1.2 (h1 ▸ hbI)).elim
    · intro e he
      rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with | _ a b =>
      change (parityGraph S).Adj a b at he
      rcases he with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · exact ⟨⟨⟨a, ha⟩, b⟩, Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hb⟩),
          rfl⟩
      · exact ⟨⟨⟨b, hb⟩, a⟩, Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_univ _, ha⟩),
          Sym2.eq_swap⟩
    · intro _ _; exact (edgePhase_mk u _ _).symm
  rw [hbij]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [prod_neg_one_pow_zmod2, Finset.mul_sum]

/-- **Eq. (6) (`eq:PQC_MBQC_equal`, `main.tex:211`)**: For any input state `ψ`,
`|LHZ_ψ⟩ = (⨂_{v ∈ V \ I} H_v) |G_ψ⟩` where `G = parityGraph S`. -/
theorem parityEncodedState_eq_hadamard_graphState {V : Type*} [Fintype V] [DecidableEq V]
    {I : Finset V} (S : ParitySpec V I) (ψ : QubitHilbert {v : V // v ∈ I}) :
    parityEncodedState S ψ =
      Matrix.toEuclideanLin (hadamardOnMat Iᶜ) (graphStateWithInput (parityGraph S) I ψ) := by
  classical
  ext u
  rw [parityEncodedState_apply, toEuclideanLin_apply]
  have hsplit :
      (∑ v : V → ZMod 2, hadamardOnMat Iᶜ u v * (graphStateWithInput (parityGraph S) I ψ).ofLp v) =
        ∑ xy : ({v : V // v ∈ I} → ZMod 2) × ({v : V // v ∉ I} → ZMod 2),
          hadamardOnMat Iᶜ u (joinAssign I xy.1 xy.2) *
            (graphStateWithInput (parityGraph S) I ψ).ofLp (joinAssign I xy.1 xy.2) :=
    Fintype.sum_equiv (splitAssignEquiv I) _ _ fun v ↦ by
      simp only [splitAssignEquiv_apply, joinAssign_split]
  rw [hsplit, Fintype.sum_prod_type]
  let x₀ : {v : V // v ∈ I} → ZMod 2 := fun i ↦ u i.1
  rw [Finset.sum_eq_single x₀]
  · have hterm : ∀ z : {v : V // v ∉ I} → ZMod 2,
        hadamardOnMat Iᶜ u (joinAssign I x₀ z) *
            (graphStateWithInput (parityGraph S) I ψ).ofLp (joinAssign I x₀ z) =
          (∏ p : {v : V // v ∉ I},
            (2 : ℂ)⁻¹ * (-1 : ℂ) ^ ((u p.1 + ∑ i ∈ S.targets p, u i) * z p).val) *
            ψ.ofLp x₀ := by
      intro z
      rw [graphStateWithInput_apply, parityGraph_edgePhase_prod]
      have hH :
          hadamardOnMat Iᶜ u (joinAssign I x₀ z) =
            ∏ p : {v : V // v ∉ I}, ((Real.sqrt 2 : ℂ)⁻¹) * (-1 : ℂ) ^ (u p.1 * z p).val := by
        rw [hadamardOnMat_eq_localProductMat, localProductMat_apply,
          ← Fintype.prod_subtype_mul_prod_subtype (fun q ↦ q ∈ I)]
        rw [Finset.prod_eq_one (fun i _ ↦ by simp [i.2, x₀, Matrix.one_apply]), one_mul]
        refine Finset.prod_congr rfl fun p _ ↦ ?_
        simp [p.2, hadamardMat_apply]
      have hjoin_I : (fun i : {v : V // v ∈ I} ↦ joinAssign I x₀ z i.1) = x₀ := by
        funext i; simp [i.2]
      have hpow_prod :
          ((Real.sqrt 2 : ℂ)⁻¹) ^ (Fintype.card {q : V // q ∉ I}) =
            ∏ _p : {v : V // v ∉ I}, ((Real.sqrt 2 : ℂ)⁻¹) := by
        rw [Finset.prod_const, Finset.card_univ]
      have hsum_targets : ∀ p : {v : V // v ∉ I},
          (∑ i ∈ S.targets p, joinAssign I x₀ z i) = ∑ i ∈ S.targets p, u i := by
        intro p
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [S.targets_subset p hi, x₀]
      have hnotI : ∀ p : {v : V // v ∉ I}, joinAssign I x₀ z p.1 = z p :=
        fun p ↦ joinAssign_of_notMem I x₀ z p.2
      rw [hH, hjoin_I, hpow_prod]
      have hrearr :
          (∏ p : {v : V // v ∉ I}, (Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (u p.1 * z p).val) *
              ((∏ p : {v : V // v ∉ I},
                  (-1 : ℂ) ^ (joinAssign I x₀ z p.1 * ∑ i ∈ S.targets p, joinAssign I x₀ z i).val) *
                ((∏ _p : {v : V // v ∉ I}, (Real.sqrt 2 : ℂ)⁻¹) * ψ.ofLp x₀)) =
            (∏ p : {v : V // v ∉ I},
              ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) *
                ((-1 : ℂ) ^ (u p.1 * z p).val *
                  (-1 : ℂ) ^ (z p * ∑ i ∈ S.targets p, u i).val)) * ψ.ofLp x₀ := by
        simp_rw [hnotI, hsum_targets]
        rw [← mul_assoc, ← mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun p _ ↦ by ring
      rw [hrearr]
      congr 1
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [inv_sqrt_two_mul_self, ← neg_one_pow_zmod2_add]
      congr 3
      ring
    simp_rw [hterm]
    rw [← Finset.sum_mul,
      ← Fintype.prod_sum (fun (p : {v : V // v ∉ I}) (b : ZMod 2) ↦
        (2 : ℂ)⁻¹ * (-1 : ℂ) ^ ((u p.1 + ∑ i ∈ S.targets p, u i) * b).val)]
    have hfac : ∀ p : {v : V // v ∉ I},
        (∑ b : ZMod 2, (2 : ℂ)⁻¹ * (-1 : ℂ) ^ ((u p.1 + ∑ i ∈ S.targets p, u i) * b).val) =
          if u p.1 = ∑ i ∈ S.targets p, u i then 1 else 0 := by
      intro p
      rw [← Finset.mul_sum, half_sum_neg_one_pow_zmod2]
      have hiff : u p.1 + ∑ i ∈ S.targets p, u i = 0 ↔ u p.1 = ∑ i ∈ S.targets p, u i := by
        constructor
        · intro h
          calc
            u p.1 = u p.1 + (∑ i ∈ S.targets p, u i) + (∑ i ∈ S.targets p, u i) := by
              rw [add_assoc, zmod2_add_self, add_zero]
            _ = ∑ i ∈ S.targets p, u i := by rw [h, zero_add]
        · intro h; rw [h, zmod2_add_self]
      by_cases h : u p.1 = ∑ i ∈ S.targets p, u i
      · rw [ite_eq_left_iff.mpr (fun h' ↦ (h' (hiff.mpr h)).elim),
          ite_eq_left_iff.mpr (fun h' ↦ (h' h).elim)]
      · rw [ite_eq_right_iff.mpr (fun h' ↦ (h (hiff.mp h')).elim),
          ite_eq_right_iff.mpr (fun h' ↦ (h h').elim)]
    simp_rw [hfac]
    by_cases hcond : ∀ (q : V) (hq : q ∉ I), u q = ∑ i ∈ S.targets ⟨q, hq⟩, u i
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hcond).elim),
        Finset.prod_eq_one (fun p _ ↦ ite_eq_left_iff.mpr (fun h ↦ (h (hcond p.1 p.2)).elim)),
        one_mul]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hcond h).elim)]
      push Not at hcond
      rcases hcond with ⟨q₀, hq₀I, hq₀ne⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ (⟨q₀, hq₀I⟩ : {v : V // v ∉ I}))
          (ite_eq_right_iff.mpr (fun h ↦ (hq₀ne h).elim)), zero_mul]
  · intro x _ hx
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    have hzero : hadamardOnMat Iᶜ u (joinAssign I x z) = 0 := by
      rw [hadamardOnMat_eq_localProductMat, localProductMat_apply]
      refine Finset.prod_eq_zero (Finset.mem_univ i₀.1) ?_
      have hni : i₀.1 ∉ Iᶜ := by simp [i₀.2]
      rw [ite_eq_right_iff.mpr (fun h ↦ (hni h).elim), joinAssign_of_mem I x z i₀.2,
        Matrix.one_apply_ne (Ne.symm hi₀)]
    rw [hzero, zero_mul]
  · intro h; exact (h (Finset.mem_univ x₀)).elim

/-- Parity-qubit rotation and `X`-basis measurement decoding operator
`D_dec(θ) = ⨂_{p ∈ V \ I} ⟨+_p| R_{Z_p}(θ_p)` (`main.tex:152`). -/
def parityDecodeOp {V : Type*} [Fintype V] [DecidableEq V] (I : Finset V)
    (θ : {p : V // p ∉ I} → ℝ) :
    QubitHilbert V →ₗ[ℂ] QubitHilbert {v : V // v ∈ I} :=
  projectCompl I (fun p ↦ star ketPlus ᵥ* rotZMat (θ p))

/-- Local data-qubit rotation operator `U_data(α, φ) = ⨂_{i ∈ I} R_{X_i}(α_i) R_{Z_i}(φ_i)`
(`main.tex:156`). -/
def dataRotationOp {V : Type*} [DecidableEq V] (I : Finset V)
    (α φ : {i : V // i ∈ I} → ℝ) :
    QubitHilbert {v : V // v ∈ I} →ₗ[ℂ] QubitHilbert {v : V // v ∈ I} :=
  Matrix.toEuclideanLin (localProductMat fun i ↦ rotXMat (α i) * rotZMat (φ i))

/-- Simultaneous `YZ`-plane projective measurement operator on `V \ I` for outcome bitstring `m`:
`⨂_{p ∈ V \ I} ⟨m_p| R_{X_p}(θ_p) = ⨂_{p ∈ V \ I} ⟨(±)_{θ_p, YZ}|` (`main.tex:221`). -/
def yzPlaneMeasureOp {V : Type*} [Fintype V] [DecidableEq V] (I : Finset V)
    (θ : {p : V // p ∉ I} → ℝ) (m : {p : V // p ∉ I} → ZMod 2) :
    QubitHilbert V →ₗ[ℂ] QubitHilbert {v : V // v ∈ I} :=
  projectCompl I (fun p ↦ star (blochPlaneKet .YZ (θ p) (m p)))

/-- **Eq. (8) (`main.tex:221`)**: `D_dec(θ) H_{V \ I} = ⨂_{v ∈ V \ I} ⟨0_v| R_{X_v}(θ_v)` equals
the positive-outcome `YZ`-plane projective measurement operator `yzPlaneMeasureOp I θ 0`. -/
theorem parityDecodeOp_comp_hadamard {V : Type*} [Fintype V] [DecidableEq V] (I : Finset V)
    (θ : {p : V // p ∉ I} → ℝ) (φ : QubitHilbert V) :
    parityDecodeOp I θ (Matrix.toEuclideanLin (hadamardOnMat Iᶜ) φ) =
      yzPlaneMeasureOp I θ 0 φ := by
  rw [parityDecodeOp, hadamardOnMat_eq_localProductMat,
    projectCompl_comp_localProductMat I _ _ (fun v hv ↦ by simp [hv]), yzPlaneMeasureOp]
  congr 1
  congr 1
  funext p
  simp only [Finset.mem_compl, p.2, not_false_eq_true, ↓reduceIte, Matrix.vecMul_vecMul,
    Pi.zero_apply]
  exact braPlus_rotZ_hadamard_eq_yzPlaneBra (θ p)

/-- **Eq. (7) (`main.tex:217`)**: A single layer of parity computation equals a single layer of
`YZ`-plane MBQC on `parityGraph S` followed by `U_data`. -/
theorem parityLayer_eq_yzMBQCLayer {V : Type*} [Fintype V] [DecidableEq V] {I : Finset V}
    (S : ParitySpec V I) (θ : {p : V // p ∉ I} → ℝ) (α φ : {i : V // i ∈ I} → ℝ)
    (ψ : QubitHilbert {v : V // v ∈ I}) :
    dataRotationOp I α φ (parityDecodeOp I θ (parityEncodedState S ψ)) =
      dataRotationOp I α φ
        (yzPlaneMeasureOp I θ 0 (graphStateWithInput (parityGraph S) I ψ)) := by
  rw [parityEncodedState_eq_hadamard_graphState, parityDecodeOp_comp_hadamard]

/-- Parameters `(θ, α, φ)` for one layer of universal parity computation (`main.tex:148-157`). -/
@[ext]
structure ParityLayer (V : Type*) (I : Finset V) where
  /-- Parity-qubit `Z`-rotation / `YZ`-plane measurement angles `θ_p`. -/
  theta : {p : V // p ∉ I} → ℝ
  /-- Data-qubit `X`-rotation angles `α_i`. -/
  alpha : {i : V // i ∈ I} → ℝ
  /-- Data-qubit `Z`-rotation angles `φ_i`. -/
  phi : {i : V // i ∈ I} → ℝ

/-- Multi-layer universal parity quantum computation operator `∏_{l=1}^L (U_data^{(l)} D_dec^{(l)}
U_enc |0⟩^{⊗ N})` (`eq:parity_comp`, `main.tex:148`). -/
def parityComputationOp {V : Type*} [Fintype V] [DecidableEq V] {I : Finset V}
    (S : ParitySpec V I) :
    List (ParityLayer V I) →
      (QubitHilbert {v : V // v ∈ I} →ₗ[ℂ] QubitHilbert {v : V // v ∈ I})
  | [] => LinearMap.id
  | layer :: rest =>
      parityComputationOp S rest ∘ₗ
        { toFun := fun ψ ↦
            dataRotationOp I layer.alpha layer.phi
              (parityDecodeOp I layer.theta (parityEncodedState S ψ))
          map_add' := fun ψ₁ ψ₂ ↦ by
            have hadd : initZeroCompl I (ψ₁ + ψ₂) = initZeroCompl I ψ₁ + initZeroCompl I ψ₂ := by
              ext v
              simp only [initZeroCompl_apply, WithLp.ofLp_add, Pi.add_apply]
              split_ifs <;> simp
            simp only [parityEncodedState, hadd, map_add]
          map_smul' := fun c ψ ↦ by
            have hsmul : initZeroCompl I (c • ψ) = c • initZeroCompl I ψ := by
              ext v
              simp only [initZeroCompl_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
              split_ifs <;> simp
            simp only [parityEncodedState, hsmul, map_smul, RingHom.id_apply] }

/-- Multi-layer repeated `YZ`-plane MBQC on graph `G` interleaved with local data-qubit rotations
`U_data^{(l)}` (`thm:parity_is_MBQC`, `main.tex:225-230`). -/
def repeatedYZMBQCOp {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (I : Finset V) :
    List (ParityLayer V I) →
      (QubitHilbert {v : V // v ∈ I} →ₗ[ℂ] QubitHilbert {v : V // v ∈ I})
  | [] => LinearMap.id
  | layer :: rest =>
      repeatedYZMBQCOp G I rest ∘ₗ
        (dataRotationOp I layer.alpha layer.phi ∘ₗ
          yzPlaneMeasureOp I layer.theta 0 ∘ₗ graphStateWithInput G I)

/-- **Theorem 1 (`thm:parity_is_MBQC`, `main.tex:229-230`)**: Universal parity quantum computing
with measurement-based decoding over any sequence of layers equals repeated measurement-based
quantum computation on the bipartite graph `parityGraph S` using only `YZ`-plane measurements
(having vanishing Bloch `X`-coordinate), interleaved with local data-qubit rotations. -/
theorem theorem_parity_is_MBQC {V : Type*} [Fintype V] [DecidableEq V] {I : Finset V}
    (S : ParitySpec V I) (layers : List (ParityLayer V I)) :
    parityComputationOp S layers = repeatedYZMBQCOp (parityGraph S) I layers ∧
      (parityGraph S).IsBipartiteWith (I : Set V) (I : Set V)ᶜ ∧
      ∀ layer ∈ layers, ∀ (p : {v : V // v ∉ I}) (m : ZMod 2),
        blochCoordX (blochPlaneKet .YZ (layer.theta p) m) = 0 := by
  refine ⟨?_, isBipartiteWith_parityGraph S, fun layer _ p m ↦ blochCoordX_blochPlaneKet_yz _ m⟩
  induction layers with
  | nil => rfl
  | cons layer rest ih =>
    apply LinearMap.ext
    intro ψ
    simp only [parityComputationOp, repeatedYZMBQCOp, LinearMap.comp_apply, ih]
    change repeatedYZMBQCOp (parityGraph S) I rest
      (dataRotationOp I layer.alpha layer.phi
        (parityDecodeOp I layer.theta (parityEncodedState S ψ))) = _
    rw [parityLayer_eq_yzMBQCLayer]

/-- Outcome-conditioned Pauli-`Z` correction on data qubits `I` for arbitrary `YZ`-plane measurement
outcomes `m : {p // p ∉ I} → ZMod 2` (`main.tex:144, 223, 253`). -/
def outcomeCorrection {V : Type*} [Fintype V] [DecidableEq V] {I : Finset V}
    (S : ParitySpec V I) (m : {p : V // p ∉ I} → ZMod 2) : PauliOp {v : V // v ∈ I} :=
  PauliOp.pauliZ fun i ↦ ∑ p : {v : V // v ∉ I}, if i.1 ∈ S.targets p then m p else 0

/-- Deterministic correction and explicit diagonal logical unitary for `YZ`-plane MBQC on
`parityGraph S`: for any outcome string `m`, applying `outcomeCorrection S m` on `I` recovers the
exact positive-outcome state `2^{-N/2} · ∏_p exp(-i (θ_p / 2) Z_{S_p}) |ψ⟩`
(`main.tex:142, 223`). -/
theorem yzMBQC_outcome_correction {V : Type*} [Fintype V] [DecidableEq V] {I : Finset V}
    (S : ParitySpec V I) (θ : {p : V // p ∉ I} → ℝ) (m : {p : V // p ∉ I} → ZMod 2)
    (ψ : QubitHilbert {v : V // v ∈ I}) :
    (outcomeCorrection S m).toLin
        (yzPlaneMeasureOp I θ m (graphStateWithInput (parityGraph S) I ψ)) =
      yzPlaneMeasureOp I θ 0 (graphStateWithInput (parityGraph S) I ψ) ∧
    ∀ x : {v : V // v ∈ I} → ZMod 2,
      (yzPlaneMeasureOp I θ 0 (graphStateWithInput (parityGraph S) I ψ)).ofLp x =
        ((Real.sqrt 2 : ℂ)⁻¹) ^ (Fintype.card {p : V // p ∉ I}) *
          (∏ p : {v : V // v ∉ I},
            if (∑ i ∈ S.targets p, if h : i ∈ I then x ⟨i, h⟩ else 0) = 0 then
              Complex.exp (((-(θ p / 2) : ℝ) : ℂ) * Complex.I)
            else Complex.exp (((θ p / 2 : ℝ) : ℂ) * Complex.I)) *
          ψ.ofLp x := by
  classical
  have hcoord : ∀ (m' : {p : V // p ∉ I} → ZMod 2) (x : {v : V // v ∈ I} → ZMod 2),
      (yzPlaneMeasureOp I θ m' (graphStateWithInput (parityGraph S) I ψ)).ofLp x =
        ((Real.sqrt 2 : ℂ)⁻¹) ^ (Fintype.card {p : V // p ∉ I}) *
          (∏ p : {v : V // v ∉ I},
            (-1 : ℂ) ^ (m' p * ∑ i ∈ S.targets p, if h : i ∈ I then x ⟨i, h⟩ else 0).val *
              if (∑ i ∈ S.targets p, if h : i ∈ I then x ⟨i, h⟩ else 0) = 0 then
                Complex.exp (((-(θ p / 2) : ℝ) : ℂ) * Complex.I)
              else Complex.exp (((θ p / 2 : ℝ) : ℂ) * Complex.I)) *
          ψ.ofLp x := by
    intro m' x
    rw [yzPlaneMeasureOp, projectCompl_apply]
    have hterm : ∀ y : {v : V // v ∉ I} → ZMod 2,
        (∏ p, star (blochPlaneKet .YZ (θ p) (m' p)) (y p)) *
            (graphStateWithInput (parityGraph S) I ψ).ofLp (joinAssign I x y) =
          (((Real.sqrt 2 : ℂ)⁻¹) ^ (Fintype.card {p : V // p ∉ I}) * ψ.ofLp x) *
            ∏ p : {v : V // v ∉ I},
              star (blochPlaneKet .YZ (θ p) (m' p)) (y p) *
                (-1 : ℂ) ^ (y p * ∑ i ∈ S.targets p, if h : i ∈ I then x ⟨i, h⟩ else 0).val := by
      intro y
      rw [graphStateWithInput_apply, parityGraph_edgePhase_prod]
      have hjoin_I : (fun i : {v : V // v ∈ I} ↦ joinAssign I x y i.1) = x := by
        funext i; simp [i.2]
      have hsum_x : ∀ p : {v : V // v ∉ I},
          (∑ i ∈ S.targets p, joinAssign I x y i) =
            ∑ i ∈ S.targets p, if h : i ∈ I then x ⟨i, h⟩ else 0 := by
        intro p
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [S.targets_subset p hi]
      have hnotI : ∀ p : {v : V // v ∉ I}, joinAssign I x y p.1 = y p :=
        fun p ↦ joinAssign_of_notMem I x y p.2
      simp_rw [hjoin_I, hnotI, hsum_x]
      rw [← mul_assoc, mul_comm _ (((Real.sqrt 2 : ℂ)⁻¹) ^ _ * _), ← Finset.prod_mul_distrib]
    simp_rw [hterm]
    rw [← Finset.mul_sum,
      ← Fintype.prod_sum (fun (p : {v : V // v ∉ I}) (b : ZMod 2) ↦
        star (blochPlaneKet .YZ (θ p) (m' p)) b *
          (-1 : ℂ) ^ (b * ∑ i ∈ S.targets p, if h : i ∈ I then x ⟨i, h⟩ else 0).val)]
    have hsingle_p : ∀ (p : {v : V // v ∉ I}),
        (∑ b : ZMod 2, star (blochPlaneKet .YZ (θ p) (m' p)) b *
            (-1 : ℂ) ^ (b * ∑ i ∈ S.targets p, if h : i ∈ I then x ⟨i, h⟩ else 0).val) =
          (-1 : ℂ) ^ (m' p * ∑ i ∈ S.targets p, if h : i ∈ I then x ⟨i, h⟩ else 0).val *
            if (∑ i ∈ S.targets p, if h : i ∈ I then x ⟨i, h⟩ else 0) = 0 then
              Complex.exp (((-(θ p / 2) : ℝ) : ℂ) * Complex.I)
            else Complex.exp (((θ p / 2 : ℝ) : ℂ) * Complex.I) := by
      intro p
      set s : ZMod 2 := ∑ i ∈ S.targets p, if h : i ∈ I then x ⟨i, h⟩ else 0
      rw [zmod2_sum]
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      rcases zmod2_cases (m' p) with hm | hm <;> rcases zmod2_cases s with hs | hs
      · simp only [hm, hs, blochPlaneKet_yz, ↓reduceIte, h10, mul_zero, ZMod.val_zero, pow_zero,
          mul_one, one_mul, Pi.star_apply, Complex.star_def, Complex.conj_ofReal, map_mul,
          Complex.conj_I]
        rw [Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
      · simp only [hm, hs, blochPlaneKet_yz, ↓reduceIte, h10, one_mul, mul_one,
          ZMod.val_zero, zmod2_val_one, pow_zero, pow_one, mul_neg_one, Pi.star_apply,
          Complex.star_def, Complex.conj_ofReal, map_mul, Complex.conj_I]
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
      · simp only [hm, hs, blochPlaneKet_yz, ↓reduceIte, h10, mul_zero, ZMod.val_zero, pow_zero,
          mul_one, one_mul, Pi.star_apply, Complex.star_def, Complex.conj_ofReal, map_mul,
          Complex.conj_I]
        rw [Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
      · simp only [hm, hs, blochPlaneKet_yz, ↓reduceIte, h10, mul_one,
          ZMod.val_zero, zmod2_val_one, pow_zero, pow_one, mul_neg_one, Pi.star_apply,
          Complex.star_def, Complex.conj_ofReal, map_mul, Complex.conj_I]
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
    simp_rw [hsingle_p]
    ring
  refine ⟨?_, fun x ↦ by simpa using hcoord 0 x⟩
  ext x
  rw [PauliOp.toLin_def, toEuclideanLin_apply]
  have hsingle :
      (∑ x' : {v : V // v ∈ I} → ZMod 2,
        (outcomeCorrection S m).toMatrix x x' *
          (yzPlaneMeasureOp I θ m (graphStateWithInput (parityGraph S) I ψ)).ofLp x') =
        (outcomeCorrection S m).toMatrix x x *
          (yzPlaneMeasureOp I θ m (graphStateWithInput (parityGraph S) I ψ)).ofLp x := by
    refine Finset.sum_eq_single x (fun x' _ hx' ↦ by simp [outcomeCorrection, hx'.symm])
      (fun h ↦ (h (Finset.mem_univ x)).elim)
  rw [hsingle, hcoord m x, hcoord 0 x]
  simp only [outcomeCorrection, PauliOp.toMatrix_apply, PauliOp.xVec_pauliZ, add_zero, ↓reduceIte,
    PauliOp.phase_pauliZ, ZMod.val_zero, pow_zero, one_mul, PauliOp.zVec_pauliZ, Pi.zero_apply,
    zero_mul]
  rw [prod_neg_one_pow_zmod2]
  have hdouble :
      (∑ i : {v : V // v ∈ I},
        (∑ p : {v : V // v ∉ I}, if i.1 ∈ S.targets p then m p else 0) * x i) =
        ∑ p : {v : V // v ∉ I},
          m p * ∑ i ∈ S.targets p, if h : i ∈ I then x ⟨i, h⟩ else 0 := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    have hite :
        (∑ i : {v : V // v ∈ I}, (if i.1 ∈ S.targets p then m p else 0) * x i) =
          ∑ i ∈ Finset.univ.filter (fun i : {v : V // v ∈ I} ↦ i.1 ∈ S.targets p),
            m p * x i := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    rw [hite]
    refine Finset.sum_nbij (fun i : {v : V // v ∈ I} ↦ i.1) ?_ ?_ ?_ ?_
    · intro i hi; exact (Finset.mem_filter.mp hi).2
    · intro a _ b _ h; exact Subtype.ext h
    · intro q hq
      exact ⟨⟨q, S.targets_subset p hq⟩,
        Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩), rfl⟩
    · intro i _; simp [i.2]
  rw [hdouble, ← prod_neg_one_pow_zmod2, Finset.prod_mul_distrib]
  have hcancel :
      (∏ p : {v : V // v ∉ I},
          (-1 : ℂ) ^ (m p * ∑ i ∈ S.targets p, if h : i ∈ I then x ⟨i, h⟩ else 0).val) *
        (∏ p : {v : V // v ∉ I},
          (-1 : ℂ) ^ (m p * ∑ i ∈ S.targets p, if h : i ∈ I then x ⟨i, h⟩ else 0).val) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun p _ ↦ ?_
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  linear_combination
    (((Real.sqrt 2 : ℂ)⁻¹) ^ (Fintype.card {p : V // p ∉ I}) *
      (∏ p : {v : V // v ∉ I},
        if (∑ i ∈ S.targets p, if h : i ∈ I then x ⟨i, h⟩ else 0) = 0 then
          Complex.exp (((-(θ p / 2) : ℝ) : ℂ) * Complex.I)
        else Complex.exp (((θ p / 2 : ℝ) : ℂ) * Complex.I)) * ψ.ofLp x) * hcancel

end Papers.arxiv_2401_10079
