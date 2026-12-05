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

public import Papers.arxiv_2401_10079.QuantumOps

import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.Ring

/-!
# Graph States with Input and Graph Stabilizer Codes

This module formalizes graph states with input `|G_ψ⟩` and their associated stabilizer codes
`{K_v = X_v ⊗ Z_{N_v^G} | v ∈ V \ I}` from Section 1 (Background, `main.tex:180-191`) of
Isaac D. Smith, Hendrik Poulsen Nautrup, and Hans J. Briegel, *Parity Quantum Computing as YZ-Plane
Measurement-Based Quantum Computing* (`arXiv:2401.10079`).

## Main definitions

* `Papers.«arxiv-2401.10079».edgePhase`: the controlled-`Z` phase `(-1)^{v(a) v(b)}` on an edge
  `s(a, b) : Sym2 V`.
* `Papers.«arxiv-2401.10079».graphEntangleMat`: the entangling unitary `∏_{e ∈ E} CZ_e` over edges
  `E` of `withoutInputEdges G I` (`main.tex:182-184`).
* `Papers.«arxiv-2401.10079».initPlusCompl`, `Papers.«arxiv-2401.10079».graphStateWithInput`:
  the encoding isometry `|ψ⟩_I ↦ |G_ψ⟩ = ∏_{e ∈ E} CZ_e (|ψ⟩_I ⊗ |+⟩^{⊗ N})` (`main.tex:184`).
* `Papers.«arxiv-2401.10079».graphStabilizerGen`, `Papers.«arxiv-2401.10079».graphCode`:
  stabilizer generators `K_v = X_v ⊗ Z_{N_v^G}` and the graph stabilizer code (`main.tex:188-190`).

## Main results

* `Papers.«arxiv-2401.10079».graphStabilizerGen_toLin_graphStateWithInput`: every `|G_ψ⟩` is
  stabilized by every `K_v` (`v ∈ V \ I`).
* `Papers.«arxiv-2401.10079».mem_graphCode_symplecticSubspace_iff`: exact characterization of
  `(graphCode G I).symplecticSubspace` via subsets `K ⊆ V \ I` and `oddNeighborhood G K`.
* `Papers.«arxiv-2401.10079».numLogicalQubits_graphCode` and
  `Papers.«arxiv-2401.10079».finrank_codeSubspace_graphCode`: the graph codespace has dimension
  `2 ^ |I|` (`main.tex:190`).
* `Papers.«arxiv-2401.10079».exists_graphStateWithInput_of_mem_codeSubspace`: `graphStateWithInput`
  surjects isometrically onto `(graphCode G I).codeSubspace`.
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

private lemma neg_one_pow_zmod2_add (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · simp
  · simp [zmod2_val_one]
  · simp [zmod2_val_one]
  · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp [h11, zmod2_val_one]

private lemma subgroup_noncommProd_mem {G : Type*} [Group G] (H : Subgroup G)
    {ι : Type*} (s : Finset ι) (f : ι → G)
    (hcomm : (s : Set ι).Pairwise fun a b ↦ Commute (f a) (f b))
    (hf : ∀ a ∈ s, f a ∈ H) :
    s.noncommProd f hcomm ∈ H := by
  classical
  induction s using Finset.induction with
  | empty => exact H.one_mem
  | insert a t hat ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hat]
    exact H.mul_mem (hf a (Finset.mem_insert_self a t))
      (ih (hcomm.mono (Finset.subset_insert a t)) (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)))

/-! ### 2. Graph entangling unitary and graph states with input -/

/-- Edge phase factor `(-1)^{v(a) v(b)}` on an unordered edge `s(a, b) : Sym2 V`. -/
def edgePhase {V : Type*} (v : V → ZMod 2) : Sym2 V → ℂ :=
  Sym2.lift ⟨fun a b ↦ (-1 : ℂ) ^ (v a * v b).val, fun a b ↦ by
    change (-1 : ℂ) ^ (v a * v b).val = (-1 : ℂ) ^ (v b * v a).val
    rw [mul_comm]⟩

/-- Evaluation of `edgePhase` on an explicit edge `s(a, b)`. -/
@[simp]
theorem edgePhase_mk {V : Type*} (v : V → ZMod 2) (a b : V) :
    edgePhase v s(a, b) = (-1 : ℂ) ^ (v a * v b).val := by
  rfl

/-- Graph entangling operator `∏_{{v, v'} ∈ E} CZ_{v, v'}` where `E` consists of all edges of `G`
not entirely contained in `I` (`main.tex:182-184`). -/
def graphEntangleMat {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (I : Finset V) :
    Matrix (V → ZMod 2) (V → ZMod 2) ℂ :=
  by
    classical
    exact ((withoutInputEdges G (I : Set V)).edgeFinset).noncommProd
      (Sym2.lift ⟨fun a b ↦ czMat a b, fun a b ↦ czMat_symm a b⟩)
      (fun e₁ _ e₂ _ _ ↦ by
        induction e₁ using Sym2.ind with | _ a b =>
        induction e₂ using Sym2.ind with | _ c d =>
        exact czMat_comm a b c d)

/-- `graphEntangleMat G I` is diagonal with entries `∏_{e ∈ E} edgePhase v e`. -/
theorem graphEntangleMat_eq_diagonal {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (I : Finset V) :
    graphEntangleMat G I =
      Matrix.diagonal fun v ↦
        ∏ e ∈ (withoutInputEdges G (I : Set V)).edgeFinset, edgePhase v e := by
  classical
  have hgen :
      ∀ (s : Finset (Sym2 V))
        (hcomm : (s : Set (Sym2 V)).Pairwise fun e₁ e₂ ↦
          Commute (Sym2.lift ⟨fun a b ↦ czMat a b, fun a b ↦ czMat_symm a b⟩ e₁)
            (Sym2.lift ⟨fun a b ↦ czMat a b, fun a b ↦ czMat_symm a b⟩ e₂)),
      s.noncommProd (Sym2.lift ⟨fun a b ↦ czMat a b, fun a b ↦ czMat_symm a b⟩) hcomm =
        Matrix.diagonal fun v ↦ ∏ e ∈ s, edgePhase v e := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro _; ext u v; simp [Matrix.one_apply, Matrix.diagonal_apply]
    | insert e t het ih =>
      intro hcomm
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ het,
        ih (hcomm.mono (Finset.subset_insert e t))]
      induction e using Sym2.ind with | _ a b =>
      change czMat a b * (Matrix.diagonal fun v ↦ ∏ e ∈ t, edgePhase v e) = _
      rw [czMat_eq_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; funext v
      rw [Finset.prod_insert het, edgePhase_mk]
  rw [graphEntangleMat]
  refine (hgen _ _).trans ?_
  congr 1; funext v
  refine Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext e; simp

/-- `graphEntangleMat G I` is unitary. -/
theorem graphEntangleMat_mem_unitaryGroup {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (I : Finset V) :
    graphEntangleMat G I ∈ Matrix.unitaryGroup (V → ZMod 2) ℂ := by
  classical
  rw [graphEntangleMat_eq_diagonal, Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext u v
  by_cases huv : u = v
  · subst huv
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply, star_prod,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun e _ ↦ ?_
    induction e using Sym2.ind with | _ a b =>
    simp only [edgePhase_mk, star_pow, star_neg, star_one, ← pow_add]
    rw [← two_mul, pow_mul, neg_one_sq, one_pow]
  · simp [huv]

/-- Input state `|ψ⟩_I ⊗ |+⟩^{⊗ N}` prepared on input qubits `I` and `|+⟩` on `V \ I`. -/
def initPlusCompl {V : Type*} [Fintype V] [DecidableEq V] (I : Finset V)
    (ψ : QubitHilbert {v : V // v ∈ I}) : QubitHilbert V :=
  WithLp.toLp 2 fun v ↦
    ((Real.sqrt 2 : ℂ)⁻¹) ^ (Fintype.card {q : V // q ∉ I}) * ψ.ofLp (fun i ↦ v i.1)

/-- Coordinate evaluation of `initPlusCompl`. -/
theorem initPlusCompl_apply {V : Type*} [Fintype V] [DecidableEq V] (I : Finset V)
    (ψ : QubitHilbert {v : V // v ∈ I}) (v : V → ZMod 2) :
    (initPlusCompl I ψ).ofLp v =
      ((Real.sqrt 2 : ℂ)⁻¹) ^ (Fintype.card {q : V // q ∉ I}) * ψ.ofLp (fun i ↦ v i.1) := by
  rfl

/-- `initPlusCompl I` is a linear isometry preserving norms. -/
theorem norm_initPlusCompl {V : Type*} [Fintype V] [DecidableEq V] (I : Finset V)
    (ψ : QubitHilbert {v : V // v ∈ I}) :
    ‖initPlusCompl I ψ‖ = ‖ψ‖ := by
  have hsq : ‖initPlusCompl I ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hsplit :
        (∑ v : V → ZMod 2, ‖(initPlusCompl I ψ).ofLp v‖ ^ 2) =
          ∑ xy : ({v : V // v ∈ I} → ZMod 2) × ({v : V // v ∉ I} → ZMod 2),
            ‖(initPlusCompl I ψ).ofLp (joinAssign I xy.1 xy.2)‖ ^ 2 :=
      Fintype.sum_equiv (splitAssignEquiv I) _ _ fun v ↦ by
        simp only [splitAssignEquiv_apply, joinAssign_split]
    rw [hsplit, Fintype.sum_prod_type]
    have hnorm_fac :
        (‖((Real.sqrt 2 : ℂ)⁻¹) ^ (Fintype.card {q : V // q ∉ I})‖ ^ 2) =
          ((2 : ℝ) ^ (Fintype.card {q : V // q ∉ I}))⁻¹ := by
      rw [norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
        ← pow_mul, mul_comm _ 2, pow_mul, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        inv_pow]
    have hinner : ∀ x : {v : V // v ∈ I} → ZMod 2,
        (∑ y : {v : V // v ∉ I} → ZMod 2,
          ‖(initPlusCompl I ψ).ofLp (joinAssign I x y)‖ ^ 2) = ‖ψ.ofLp x‖ ^ 2 := by
      intro x
      have hterm : ∀ y : {v : V // v ∉ I} → ZMod 2,
          ‖(initPlusCompl I ψ).ofLp (joinAssign I x y)‖ ^ 2 =
            ((2 : ℝ) ^ (Fintype.card {q : V // q ∉ I}))⁻¹ * ‖ψ.ofLp x‖ ^ 2 := by
        intro y
        have hjoin : (fun i : {v : V // v ∈ I} ↦ joinAssign I x y i.1) = x := by
          funext i; simp [i.2]
        simp only [initPlusCompl_apply, hjoin, norm_mul, mul_pow, hnorm_fac]
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, ZMod.card,
        Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ (two_ne_zero : (2 : ℝ) ≠ 0)), one_mul]
    simp_rw [hinner]
  nlinarith [norm_nonneg (initPlusCompl I ψ), norm_nonneg ψ]

/-- Graph state with input `|G_ψ⟩ = ∏_{{v, v'} ∈ E} CZ_{v, v'} (|ψ⟩_I ⊗ |+⟩^{⊗ N})`
(`main.tex:184`). -/
def graphStateWithInput {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (I : Finset V) :
    QubitHilbert {v : V // v ∈ I} →ₗ[ℂ] QubitHilbert V where
  toFun ψ := Matrix.toEuclideanLin (graphEntangleMat G I) (initPlusCompl I ψ)
  map_add' ψ φ := by
    have hadd : initPlusCompl I (ψ + φ) = initPlusCompl I ψ + initPlusCompl I φ := by
      ext v; simp [initPlusCompl_apply, mul_add]
    rw [hadd, map_add]
  map_smul' c ψ := by
    have hsmul : initPlusCompl I (c • ψ) = c • initPlusCompl I ψ := by
      ext v; simp [initPlusCompl_apply, mul_left_comm]
    rw [hsmul, map_smul, RingHom.id_apply]

/-- Explicit coordinate formula for `|G_ψ⟩`. -/
theorem graphStateWithInput_apply {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (I : Finset V) (ψ : QubitHilbert {v : V // v ∈ I}) (u : V → ZMod 2) :
    (graphStateWithInput G I ψ).ofLp u =
      (∏ e ∈ (withoutInputEdges G (I : Set V)).edgeFinset, edgePhase u e) *
        (((Real.sqrt 2 : ℂ)⁻¹) ^ (Fintype.card {q : V // q ∉ I}) * ψ.ofLp (fun i ↦ u i.1)) := by
  change (Matrix.toEuclideanLin (graphEntangleMat G I) (initPlusCompl I ψ)).ofLp u = _
  rw [graphEntangleMat_eq_diagonal, toEuclideanLin_apply]
  rw [Finset.sum_eq_single u (fun v _ hv ↦ by simp [hv.symm])
    (fun h ↦ (h (Finset.mem_univ u)).elim)]
  simp [initPlusCompl_apply]

/-- `graphStateWithInput G I` preserves norms (is an isometry `H_I → H_V`). -/
theorem norm_graphStateWithInput {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (I : Finset V) (ψ : QubitHilbert {v : V // v ∈ I}) :
    ‖graphStateWithInput G I ψ‖ = ‖ψ‖ := by
  change ‖Matrix.toEuclideanLin (graphEntangleMat G I) (initPlusCompl I ψ)‖ = ‖ψ‖
  rw [norm_toEuclideanLin_of_mem_unitaryGroup (graphEntangleMat_mem_unitaryGroup G I),
    norm_initPlusCompl]

/-- `graphStateWithInput G I` is injective. -/
theorem graphStateWithInput_injective {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (I : Finset V) : Function.Injective (graphStateWithInput G I) := by
  intro ψ φ h
  have h0 : ‖ψ - φ‖ = 0 := by
    rw [← norm_graphStateWithInput G I (ψ - φ), map_sub, h, sub_self, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-! ### 3. Graph-code stabilizer generators and codespace dimension -/

/-- Graph-code stabilizer generator `K_v = X_v ⊗ Z_{N_v^G}` for a non-input vertex `v ∈ V \ I`
(`main.tex:188`). -/
def graphStabilizerGen {V : Type*} [DecidableEq V] (G : SimpleGraph V) (I : Finset V)
    (v : {q : V // q ∉ I}) : PauliOp V :=
  by classical exact PauliOp.mk 0 (Pi.single v.1 1) (fun w ↦ if G.Adj v.1 w then 1 else 0)

/-- Phase of `graphStabilizerGen G I v` is `0`. -/
@[simp]
theorem graphStabilizerGen_phase {V : Type*} [DecidableEq V] (G : SimpleGraph V) (I : Finset V)
    (v : {q : V // q ∉ I}) : (graphStabilizerGen G I v).phase = 0 := by
  classical
  simp [graphStabilizerGen]

/-- `X`-vector coordinates of `graphStabilizerGen G I v`. -/
theorem graphStabilizerGen_xVec {V : Type*} [DecidableEq V] (G : SimpleGraph V) (I : Finset V)
    (v : {q : V // q ∉ I}) (w : V) :
    (graphStabilizerGen G I v).xVec w = if w = v.1 then 1 else 0 := by
  classical
  simp [graphStabilizerGen, Pi.single_apply]

/-- `Z`-vector coordinates of `graphStabilizerGen G I v`. -/
theorem graphStabilizerGen_zVec {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (I : Finset V) (v : {q : V // q ∉ I}) (w : V) :
    (graphStabilizerGen G I v).zVec w = if G.Adj v.1 w then 1 else 0 := by
  classical
  simp only [graphStabilizerGen]
  convert rfl

/-- Any two graph-code stabilizer generators `K_u, K_v` commute. -/
theorem commute_graphStabilizerGen {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (I : Finset V) (u v : {q : V // q ∉ I}) :
    Commute (graphStabilizerGen G I u) (graphStabilizerGen G I v) := by
  classical
  rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def]
  simp_rw [PauliOp.symplecticVec_apply, graphStabilizerGen_xVec, graphStabilizerGen_zVec]
  rw [Finset.sum_add_distrib]
  have h1 :
      (∑ q : V, (if q = u.1 then (1 : ZMod 2) else 0) * if G.Adj v.1 q then 1 else 0) =
        if G.Adj v.1 u.1 then 1 else 0 := by
    rw [Finset.sum_eq_single u.1 (fun q _ hq ↦ by simp [hq]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp
  have h2 :
      (∑ q : V, (if G.Adj u.1 q then (1 : ZMod 2) else 0) * if q = v.1 then 1 else 0) =
        if G.Adj u.1 v.1 then 1 else 0 := by
    rw [Finset.sum_eq_single v.1 (fun q _ hq ↦ by simp [hq]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp
  rw [h1, h2]
  by_cases hadj : G.Adj u.1 v.1
  · simp [hadj, hadj.symm, zmod2_add_self]
  · have hadj' : ¬ G.Adj v.1 u.1 := fun h ↦ hadj h.symm
    simp [hadj, hadj']

/-- Every graph state with input `|G_ψ⟩` is stabilized by `K_v = X_v ⊗ Z_{N_v^G}` for all
`v ∈ V \ I` (`main.tex:186-189`). -/
theorem graphStabilizerGen_toLin_graphStateWithInput {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (I : Finset V) (v : {q : V // q ∉ I})
    (ψ : QubitHilbert {q : V // q ∈ I}) :
    (graphStabilizerGen G I v).toLin (graphStateWithInput G I ψ) =
      graphStateWithInput G I ψ := by
  classical
  ext u
  rw [PauliOp.toLin_def, toEuclideanLin_apply]
  let u' : V → ZMod 2 := u + (graphStabilizerGen G I v).xVec
  have hu' : u' + (graphStabilizerGen G I v).xVec = u := by
    ext q
    simp only [u', Pi.add_apply]
    rw [add_assoc, zmod2_add_self, add_zero]
  have hsingle :
      (∑ w : V → ZMod 2, (graphStabilizerGen G I v).toMatrix u w *
          (graphStateWithInput G I ψ).ofLp w) =
        (graphStabilizerGen G I v).toMatrix u u' * (graphStateWithInput G I ψ).ofLp u' := by
    refine Finset.sum_eq_single u' (fun w _ hw ↦ ?_) (fun h ↦ (h (Finset.mem_univ u')).elim)
    have hne : u ≠ w + (graphStabilizerGen G I v).xVec := by
      intro heq
      apply hw
      ext q
      have hq := congrFun heq q
      simp only [u', Pi.add_apply] at hq ⊢
      rw [hq, add_assoc, zmod2_add_self, add_zero]
    rw [PauliOp.toMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), zero_mul]
  rw [hsingle, PauliOp.toMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ (h hu'.symm).elim),
    graphStabilizerGen_phase, ZMod.val_zero, pow_zero, one_mul,
    graphStateWithInput_apply, graphStateWithInput_apply]
  have hu'_I : (fun i : {q : V // q ∈ I} ↦ u' i.1) = fun i ↦ u i.1 := by
    funext i
    have hne : i.1 ≠ v.1 := fun h ↦ v.2 (h ▸ i.2)
    simp [u', graphStabilizerGen_xVec, hne]
  rw [hu'_I, ← mul_assoc]
  congr 1
  have hE_split :
      (∏ e ∈ (withoutInputEdges G (I : Set V)).edgeFinset, edgePhase u' e) =
        (∏ w ∈ G.neighborFinset v.1, (-1 : ℂ) ^ (u w).val) *
          ∏ e ∈ (withoutInputEdges G (I : Set V)).edgeFinset, edgePhase u e := by
    let E := (withoutInputEdges G (I : Set V)).edgeFinset
    have hratio :
        (∏ e ∈ E, edgePhase u' e) =
          (∏ e ∈ E.filter (fun e ↦ v.1 ∈ e), edgePhase u' e) *
            ∏ e ∈ E.filter (fun e ↦ v.1 ∉ e), edgePhase u' e :=
      (Finset.prod_filter_mul_prod_filter_not E (fun e ↦ v.1 ∈ e) _).symm
    have hratio_u :
        (∏ e ∈ E, edgePhase u e) =
          (∏ e ∈ E.filter (fun e ↦ v.1 ∈ e), edgePhase u e) *
            ∏ e ∈ E.filter (fun e ↦ v.1 ∉ e), edgePhase u e :=
      (Finset.prod_filter_mul_prod_filter_not E (fun e ↦ v.1 ∈ e) _).symm
    have hnot :
        (∏ e ∈ E.filter (fun e ↦ v.1 ∉ e), edgePhase u' e) =
          ∏ e ∈ E.filter (fun e ↦ v.1 ∉ e), edgePhase u e := by
      refine Finset.prod_congr rfl fun e he ↦ ?_
      have hnv : v.1 ∉ e := (Finset.mem_filter.mp he).2
      induction e using Sym2.ind with | _ a b =>
      have ha : a ≠ v.1 := fun h ↦ hnv (h ▸ Sym2.mem_mk_left a b)
      have hb : b ≠ v.1 := fun h ↦ hnv (h ▸ Sym2.mem_mk_right a b)
      simp [edgePhase_mk, u', graphStabilizerGen_xVec, ha, hb]
    have hmaps : ∀ w ∈ G.neighborFinset v.1, s(v.1, w) ∈ E.filter (fun e ↦ v.1 ∈ e) := by
      intro w hw
      rw [Finset.mem_filter]
      refine ⟨?_, Sym2.mem_mk_left v.1 w⟩
      rw [SimpleGraph.mem_edgeFinset]
      change (withoutInputEdges G (I : Set V)).Adj v.1 w
      rw [withoutInputEdges_adj]
      exact ⟨(SimpleGraph.mem_neighborFinset G v.1 w).mp hw, fun ⟨hvI, _⟩ ↦ v.2 hvI⟩
    have hinj : Set.InjOn (fun w : V ↦ s(v.1, w)) (G.neighborFinset v.1 : Set V) := by
      intro w₁ _ w₂ _ h
      rcases Sym2.eq_iff.mp h with ⟨_, hw⟩ | ⟨h1, h2⟩
      · exact hw
      · exact h2.trans h1
    have hsurj : Set.SurjOn (fun w : V ↦ s(v.1, w)) (G.neighborFinset v.1 : Set V)
        (E.filter (fun e ↦ v.1 ∈ e) : Set (Sym2 V)) := by
      intro e he
      rw [Finset.mem_coe, Finset.mem_filter] at he
      rcases he with ⟨heE, hvmem⟩
      induction e using Sym2.ind with | _ a b =>
      rw [SimpleGraph.mem_edgeFinset] at heE
      have hadj : G.Adj a b := ((withoutInputEdges_adj G (I : Set V)).mp heE).1
      rcases Sym2.mem_iff.mp hvmem with h1 | h1
      · refine ⟨b, Finset.mem_coe.mpr ((SimpleGraph.mem_neighborFinset G v.1 b).mpr ?_), ?_⟩
        · rwa [h1]
        · rw [h1]
      · refine ⟨a, Finset.mem_coe.mpr ((SimpleGraph.mem_neighborFinset G v.1 a).mpr ?_), ?_⟩
        · rw [h1]; exact hadj.symm
        · rw [h1, Sym2.eq_swap]
    have hbij1 :
        (∏ e ∈ E.filter (fun e ↦ v.1 ∈ e), edgePhase u' e) =
          ∏ w ∈ G.neighborFinset v.1, (-1 : ℂ) ^ ((u v.1 + 1) * u w).val := by
      refine (Finset.prod_nbij (fun w ↦ s(v.1, w)) hmaps hinj hsurj ?_).symm
      intro w hw
      have hne : w ≠ v.1 := (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G v.1 w).mp hw)).symm
      simp [edgePhase_mk, u', graphStabilizerGen_xVec, hne]
    have hbij2 :
        (∏ e ∈ E.filter (fun e ↦ v.1 ∈ e), edgePhase u e) =
          ∏ w ∈ G.neighborFinset v.1, (-1 : ℂ) ^ (u v.1 * u w).val :=
      (Finset.prod_nbij (fun w ↦ s(v.1, w)) hmaps hinj hsurj fun _ _ ↦ rfl).symm
    have hinc :
        (∏ e ∈ E.filter (fun e ↦ v.1 ∈ e), edgePhase u' e) =
          (∏ w ∈ G.neighborFinset v.1, (-1 : ℂ) ^ (u w).val) *
            ∏ e ∈ E.filter (fun e ↦ v.1 ∈ e), edgePhase u e := by
      rw [hbij1, hbij2, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      rw [add_mul, one_mul, add_comm (u v.1 * u w), neg_one_pow_zmod2_add]
    rw [hratio, hinc, hnot, mul_assoc, ← hratio_u]
  have hZprod :
      (∏ q : V, (-1 : ℂ) ^ ((graphStabilizerGen G I v).zVec q * u' q).val) =
        ∏ w ∈ G.neighborFinset v.1, (-1 : ℂ) ^ (u w).val := by
    rw [← Finset.prod_subset (Finset.subset_univ (G.neighborFinset v.1))]
    · refine Finset.prod_congr rfl fun w hw ↦ ?_
      have hadj : G.Adj v.1 w := (SimpleGraph.mem_neighborFinset G v.1 w).mp hw
      have hne : w ≠ v.1 := (G.ne_of_adj hadj).symm
      simp [graphStabilizerGen_zVec, hadj, u', graphStabilizerGen_xVec, hne]
    · intro q _ hq
      have hnot : ¬ G.Adj v.1 q := by simpa [SimpleGraph.mem_neighborFinset] using hq
      simp [graphStabilizerGen_zVec, hnot]
  rw [hZprod, hE_split, ← mul_assoc, ← Finset.prod_mul_distrib]
  have hsq1 : (∏ w ∈ G.neighborFinset v.1, (-1 : ℂ) ^ (u w).val * (-1 : ℂ) ^ (u w).val) = 1 := by
    refine Finset.prod_eq_one fun w _ ↦ ?_
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [hsq1, one_mul]

/-- The graph stabilizer code generated by `{K_v | v ∈ V \ I}` (`main.tex:186-190`). -/
def graphCode {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (I : Finset V) :
    StabilizerCode V where
  stabilizer := Subgroup.closure (Set.range (graphStabilizerGen G I))
  comm_stabilizer := fun P Q hP hQ ↦ by
    refine Subgroup.closure_induction (p := fun R _ ↦ Commute R Q) (fun R hR ↦ ?_)
      (Commute.one_left Q) (fun R₁ R₂ _ _ h1 h2 ↦ h1.mul_left h2)
      (fun R _ hR ↦ hR.inv_left) hP
    rcases hR with ⟨u, rfl⟩
    refine Subgroup.closure_induction (p := fun S _ ↦ Commute (graphStabilizerGen G I u) S)
      (fun S hS ↦ ?_) (Commute.one_right _)
      (fun S₁ S₂ _ _ h1 h2 ↦ h1.mul_right h2) (fun S _ hS ↦ hS.inv_right) hQ
    rcases hS with ⟨v, rfl⟩
    exact commute_graphStabilizerGen G I u v
  negOne_notMem := fun hneg ↦ by
    let φ : QubitHilbert V := graphStateWithInput G I (ket 0)
    have hfix : ∀ P ∈ Subgroup.closure (Set.range (graphStabilizerGen G I)), P.toLin φ = φ := by
      intro P hP
      refine Subgroup.closure_induction (p := fun Q _ ↦ Q.toLin φ = φ) (fun Q hQ ↦ ?_)
        (by simp) (fun Q R _ _ hQ hR ↦ by rw [PauliOp.toLin_mul, LinearMap.comp_apply, hR, hQ])
        (fun Q _ hQ ↦ by
          have h1 : (Q⁻¹ * Q).toLin φ = φ := by simp
          rw [PauliOp.toLin_mul, LinearMap.comp_apply, hQ] at h1
          exact h1) hP
      rcases hQ with ⟨v, rfl⟩
      exact graphStabilizerGen_toLin_graphStateWithInput G I v (ket 0)
    have h1 : PauliOp.negOne.toLin φ = φ := hfix PauliOp.negOne hneg
    have h2 : PauliOp.negOne.toLin φ = -φ := by
      rw [PauliOp.toLin_def, PauliOp.toMatrix_negOne]
      ext u; simp
    have hφ0 : φ = 0 := by
      have hsum : φ + φ = 0 := by
        calc
          φ + φ = φ + -φ := by rw [← h2, h1]
          _ = 0 := add_neg_cancel φ
      have h2φ : (2 : ℂ) • φ = 0 := by rw [two_smul]; exact hsum
      exact (smul_eq_zero.mp h2φ).resolve_left two_ne_zero
    have hnorm : ‖φ‖ = 1 := by
      rw [norm_graphStateWithInput, norm_ket]
    rw [hφ0, norm_zero] at hnorm
    norm_num at hnorm

/-- The stabilizer of `graphCode G I` is generated by `graphStabilizerGen G I`. -/
theorem graphCode_stabilizer_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (I : Finset V) :
    (graphCode G I).stabilizer = Subgroup.closure (Set.range (graphStabilizerGen G I)) := by
  rfl

/-- Every graph state with input `|G_ψ⟩` lies in `(graphCode G I).codeSubspace`. -/
theorem graphStateWithInput_mem_codeSubspace {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (I : Finset V) (ψ : QubitHilbert {q : V // q ∈ I}) :
    graphStateWithInput G I ψ ∈ (graphCode G I).codeSubspace := by
  rw [StabilizerCode.mem_codeSubspace_iff]
  intro P hP
  refine Subgroup.closure_induction
    (p := fun Q _ ↦ Q.toLin (graphStateWithInput G I ψ) = graphStateWithInput G I ψ)
    (fun Q hQ ↦ ?_) (by simp)
    (fun Q R _ _ hQ hR ↦ by rw [PauliOp.toLin_mul, LinearMap.comp_apply, hR, hQ])
    (fun Q _ hQ ↦ by
      have h1 : (Q⁻¹ * Q).toLin (graphStateWithInput G I ψ) = graphStateWithInput G I ψ := by simp
      rw [PauliOp.toLin_mul, LinearMap.comp_apply, hQ] at h1
      exact h1) hP
  rcases hQ with ⟨v, rfl⟩
  exact graphStabilizerGen_toLin_graphStateWithInput G I v ψ

/-- Characterization of the binary symplectic subspace of `graphCode G I`: a symplectic vector `w`
lies in `(graphCode G I).symplecticSubspace` iff its `X`-support `K` is disjoint from `I` and its
`Z`-support equals `Odd_G(K)`. -/
theorem mem_graphCode_symplecticSubspace_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (I : Finset V) (w : V → ZMod 2 × ZMod 2) :
    w ∈ (graphCode G I).symplecticSubspace ↔
      ∃ K : Finset V, (∀ u ∈ K, u ∉ I) ∧
        (∀ q, (w q).1 = 1 ↔ q ∈ K) ∧
        (∀ q, (w q).2 = 1 ↔ q ∈ oddNeighborhood G K) := by
  classical
  have hodd_zmod : ∀ (K : Finset V) (q : V),
      (∑ u ∈ K, if G.Adj u q then (1 : ZMod 2) else 0) = 1 ↔ q ∈ oddNeighborhood G K := by
    intro K q
    have hsum :
        (∑ u ∈ K, if G.Adj u q then (1 : ZMod 2) else 0) =
          ((K.filter (G.Adj q)).card : ZMod 2) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hadj : G.Adj u q
      · simp [hadj, hadj.symm]
      · have hadj' : ¬ G.Adj q u := fun h ↦ hadj h.symm
        simp [hadj, hadj']
    rw [hsum, mem_oddNeighborhood_iff]
    constructor
    · intro h1
      by_contra hnot
      rw [Nat.not_odd_iff_even] at hnot
      obtain ⟨k, hk⟩ := hnot
      rw [hk, Nat.cast_add, zmod2_add_self] at h1
      revert h1; decide
    · rintro ⟨k, hk⟩
      rw [hk, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      have h20 : (2 : ZMod 2) = 0 := by decide
      rw [h20, zero_mul, zero_add, Nat.cast_one]
  rw [StabilizerCode.mem_symplecticSubspace_iff]
  constructor
  · rintro ⟨P, hP, rfl⟩
    have hgen :
        ∀ P ∈ Subgroup.closure (Set.range (graphStabilizerGen G I)),
          (∀ i ∈ I, P.xVec i = 0) ∧
            ∀ q, P.zVec q = ∑ u : V, if G.Adj u q then P.xVec u else 0 := by
      intro P hP
      refine Subgroup.closure_induction
        (p := fun Q _ ↦ (∀ i ∈ I, Q.xVec i = 0) ∧
          ∀ q, Q.zVec q = ∑ u : V, if G.Adj u q then Q.xVec u else 0)
        (fun Q hQ ↦ ?_) ⟨fun _ _ ↦ rfl, fun q ↦ by simp⟩
        (fun Q R _ _ hQ hR ↦ ?_) (fun Q _ hQ ↦ ?_) hP
      · rcases hQ with ⟨v, rfl⟩
        refine ⟨fun i hi ↦ ?_, fun q ↦ ?_⟩
        · have hne : i ≠ v.1 := fun h ↦ v.2 (h ▸ hi)
          simp [graphStabilizerGen_xVec, hne]
        · rw [graphStabilizerGen_zVec]
          rw [Finset.sum_eq_single v.1]
          · simp [graphStabilizerGen_xVec]
          · intro u _ hu; simp [graphStabilizerGen_xVec, hu]
          · intro h; exact (h (Finset.mem_univ _)).elim
      · refine ⟨fun i hi ↦ by simp [PauliOp.xVec_mul, hQ.1 i hi, hR.1 i hi], fun q ↦ ?_⟩
        simp only [PauliOp.zVec_mul, PauliOp.xVec_mul, Pi.add_apply, hQ.2 q, hR.2 q,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> simp
      · exact ⟨fun i hi ↦ by simpa [PauliOp.xVec_inv] using hQ.1 i hi,
          fun q ↦ by simpa [PauliOp.zVec_inv, PauliOp.xVec_inv] using hQ.2 q⟩
    obtain ⟨hI0, hZ⟩ := hgen P hP
    let K : Finset V := Finset.univ.filter fun u ↦ P.xVec u = 1
    refine ⟨K, fun u hu huI ↦ ?_, fun q ↦ ?_, fun q ↦ ?_⟩
    · have h1 : P.xVec u = 1 := (Finset.mem_filter.mp hu).2
      have h0 : P.xVec u = 0 := hI0 u huI
      rw [h0] at h1
      revert h1; decide
    · simp [PauliOp.symplecticVec_apply, K]
    · rw [PauliOp.symplecticVec_apply, hZ q, ← hodd_zmod K q]
      have hsum_eq :
          (∑ u : V, if G.Adj u q then P.xVec u else 0) =
            ∑ u ∈ K, if G.Adj u q then (1 : ZMod 2) else 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ K)]
        · refine Finset.sum_congr rfl fun u hu ↦ ?_
          have h1 : P.xVec u = 1 := (Finset.mem_filter.mp hu).2
          simp [h1]
        · intro u _ hu
          have hne : P.xVec u ≠ 1 := by simpa [K] using hu
          have h0 : P.xVec u = 0 := (zmod2_cases (P.xVec u)).resolve_right hne
          simp [h0]
      rw [hsum_eq]
  · rintro ⟨K, hKI, hX, hZ⟩
    let Ksub : Finset {v : V // v ∉ I} := Finset.univ.filter fun v ↦ v.1 ∈ K
    let hcomm : (Ksub : Set {v : V // v ∉ I}).Pairwise fun a b ↦
        Commute (graphStabilizerGen G I a) (graphStabilizerGen G I b) :=
      fun a _ b _ _ ↦ commute_graphStabilizerGen G I a b
    let P : PauliOp V := Ksub.noncommProd (graphStabilizerGen G I) hcomm
    have hP_mem : P ∈ (graphCode G I).stabilizer :=
      subgroup_noncommProd_mem (graphCode G I).stabilizer Ksub (graphStabilizerGen G I) hcomm
        fun v _ ↦ Subgroup.subset_closure ⟨v, rfl⟩
    have hx_gen :
        ∀ (s : Finset {v : V // v ∉ I})
          (hc : (s : Set {v : V // v ∉ I}).Pairwise fun a b ↦
            Commute (graphStabilizerGen G I a) (graphStabilizerGen G I b)) (q : V),
        (s.noncommProd (graphStabilizerGen G I) hc).xVec q =
          ∑ v ∈ s, (graphStabilizerGen G I v).xVec q := by
      intro s
      induction s using Finset.induction with
      | empty => intro _ q; simp
      | insert a t hat ih =>
        intro hc q
        rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hat, PauliOp.xVec_mul, Pi.add_apply,
          ih (hc.mono (Finset.subset_insert a t)) q, Finset.sum_insert hat]
    have hz_gen :
        ∀ (s : Finset {v : V // v ∉ I})
          (hc : (s : Set {v : V // v ∉ I}).Pairwise fun a b ↦
            Commute (graphStabilizerGen G I a) (graphStabilizerGen G I b)) (q : V),
        (s.noncommProd (graphStabilizerGen G I) hc).zVec q =
          ∑ v ∈ s, (graphStabilizerGen G I v).zVec q := by
      intro s
      induction s using Finset.induction with
      | empty => intro _ q; simp
      | insert a t hat ih =>
        intro hc q
        rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hat, PauliOp.zVec_mul, Pi.add_apply,
          ih (hc.mono (Finset.subset_insert a t)) q, Finset.sum_insert hat]
    refine ⟨P, hP_mem, ?_⟩
    ext q
    · rw [PauliOp.symplecticVec_apply]
      have hPx : P.xVec q = if q ∈ K then 1 else 0 := by
        change (Ksub.noncommProd (graphStabilizerGen G I) hcomm).xVec q = _
        rw [hx_gen Ksub hcomm q]
        by_cases hqK : q ∈ K
        · rw [ite_eq_left_iff.mpr (fun h ↦ (h hqK).elim)]
          have hqI : q ∉ I := hKI q hqK
          rw [Finset.sum_eq_single ⟨q, hqI⟩]
          · simp [graphStabilizerGen_xVec]
          · intro v _ hv
            have hne : q ≠ v.1 := fun h ↦ hv (Subtype.ext h.symm)
            simp [graphStabilizerGen_xVec, hne]
          · intro h; exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqK⟩)).elim
        · rw [ite_eq_right_iff.mpr (fun h ↦ (hqK h).elim)]
          refine Finset.sum_eq_zero fun v hv ↦ ?_
          have hvK : v.1 ∈ K := (Finset.mem_filter.mp hv).2
          have hne : q ≠ v.1 := fun h ↦ hqK (h ▸ hvK)
          simp [graphStabilizerGen_xVec, hne]
      rw [hPx]
      by_cases hqK : q ∈ K
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hqK).elim), (hX q).mpr hqK]
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hqK h).elim)]
        exact ((zmod2_cases (w q).1).resolve_right (fun h1 ↦ hqK ((hX q).mp h1))).symm
    · rw [PauliOp.symplecticVec_apply]
      have hPz : P.zVec q = ∑ u ∈ K, if G.Adj u q then (1 : ZMod 2) else 0 := by
        change (Ksub.noncommProd (graphStabilizerGen G I) hcomm).zVec q = _
        rw [hz_gen Ksub hcomm q]
        refine Finset.sum_nbij (fun v : {v : V // v ∉ I} ↦ v.1) ?_ ?_ ?_ ?_
        · intro v hv; exact (Finset.mem_filter.mp hv).2
        · intro a _ b _ h; exact Subtype.ext h
        · intro u hu; exact ⟨⟨u, hKI u hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩
        · intro v _; exact graphStabilizerGen_zVec G I v q
      by_cases hqOdd : q ∈ oddNeighborhood G K
      · rw [hPz, (hodd_zmod K q).mpr hqOdd, (hZ q).mpr hqOdd]
      · have h1 : P.zVec q = 0 :=
          (zmod2_cases (P.zVec q)).resolve_right fun h ↦ hqOdd ((hodd_zmod K q).mp (hPz ▸ h))
        have h2 : (w q).2 = 0 :=
          (zmod2_cases (w q).2).resolve_right fun h ↦ hqOdd ((hZ q).mp h)
        rw [h1, h2]

/-- The graph code `(graphCode G I)` encodes `|I|` logical qubits (`main.tex:190`). -/
theorem numLogicalQubits_graphCode {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (I : Finset V) : (graphCode G I).numLogicalQubits = I.card := by
  classical
  have hcard_symp : Nat.card (graphCode G I).symplecticSubspace =
      2 ^ (Fintype.card {v : V // v ∉ I}) := by
    let e : ({v : V // v ∉ I} → ZMod 2) ≃ (graphCode G I).symplecticSubspace := {
      toFun := fun x ↦
        ⟨fun q ↦ (if h : q ∉ I then x ⟨q, h⟩ else 0,
            if q ∈ oddNeighborhood G ((Finset.univ.filter fun v : {v : V // v ∉ I} ↦ x v = 1).map
              ⟨Subtype.val, Subtype.val_injective⟩) then 1 else 0),
          (mem_graphCode_symplecticSubspace_iff G I _).mpr <| by
            let K := (Finset.univ.filter fun v : {v : V // v ∉ I} ↦ x v = 1).map
              ⟨Subtype.val, Subtype.val_injective⟩
            refine ⟨K, ?_, ?_, ?_⟩
            · intro u hu
              simp only [K, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
                Function.Embedding.coeFn_mk, true_and] at hu
              rcases hu with ⟨v, _, rfl⟩
              exact v.2
            · intro q
              change (if h : q ∉ I then x ⟨q, h⟩ else 0) = 1 ↔ q ∈ K
              split_ifs with hq
              · simp only [K, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
                  Function.Embedding.coeFn_mk, true_and]
                constructor
                · intro h01; exfalso; revert h01; decide
                · rintro ⟨v, _, hvq⟩; exact (v.2 (hvq.symm ▸ hq)).elim
              · simp only [K, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
                  Function.Embedding.coeFn_mk, true_and]
                constructor
                · intro hx; exact ⟨⟨q, hq⟩, hx, rfl⟩
                · rintro ⟨v, hv1, hvq⟩
                  have hv : v = ⟨q, hq⟩ := Subtype.ext hvq
                  rwa [← hv]
            · intro q
              change (if q ∈ oddNeighborhood G K then (1 : ZMod 2) else 0) = 1 ↔
                q ∈ oddNeighborhood G K
              by_cases hodd : q ∈ oddNeighborhood G K
              · simp [hodd]
              · simp [hodd]⟩
      invFun := fun w v ↦ (w.1 v.1).1
      left_inv := fun x ↦ by
        funext v
        simp [v.2]
      right_inv := fun w ↦ by
        obtain ⟨K, hKI, hX, hZ⟩ := (mem_graphCode_symplecticSubspace_iff G I w.1).mp w.2
        have hKeq :
            (Finset.univ.filter fun v : {v : V // v ∉ I} ↦ (w.1 v.1).1 = 1).map
              ⟨Subtype.val, Subtype.val_injective⟩ = K := by
          ext q
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
            Function.Embedding.coeFn_mk, true_and]
          constructor
          · rintro ⟨v, hv1, rfl⟩
            exact (hX v.1).mp hv1
          · intro hqK
            exact ⟨⟨q, hKI q hqK⟩, (hX q).mpr hqK, rfl⟩
        apply Subtype.ext
        ext q
        · by_cases hq : q ∉ I
          · simp [hq]
          · simp only [hq, ↓reduceDIte]
            exact ((zmod2_cases (w.1 q).1).resolve_right
              (fun h1 ↦ hq (hKI q ((hX q).mp h1)))).symm
        · simp only [hKeq]
          by_cases hodd : q ∈ oddNeighborhood G K
          · rw [ite_eq_left_iff.mpr (fun h ↦ (h hodd).elim), (hZ q).mpr hodd]
          · rw [ite_eq_right_iff.mpr (fun h ↦ (hodd h).elim)]
            exact ((zmod2_cases (w.1 q).2).resolve_right (fun h1 ↦ hodd ((hZ q).mp h1))).symm
    }
    rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]
  have hcard_finrank : Nat.card (graphCode G I).symplecticSubspace =
      2 ^ Module.finrank (ZMod 2) (graphCode G I).symplecticSubspace := by
    rw [← Nat.card_congr (graphCode G I).stabilizerEquivSymplecticSubspace,
      (graphCode G I).natCard_stabilizer]
  have hfinrank :
      Module.finrank (ZMod 2) (graphCode G I).symplecticSubspace =
        Fintype.card {v : V // v ∉ I} := by
    have hpow : (2 : ℕ) ^ Module.finrank (ZMod 2) (graphCode G I).symplecticSubspace =
        2 ^ Fintype.card {v : V // v ∉ I} := hcard_finrank.symm.trans hcard_symp
    exact Nat.pow_right_injective (by decide : 1 < 2) hpow
  rw [StabilizerCode.numLogicalQubits_def, hfinrank]
  have hcompl : Fintype.card {v : V // v ∉ I} = Fintype.card V - Fintype.card {v : V // v ∈ I} :=
    Fintype.card_subtype_compl (fun v ↦ v ∈ I)
  have hle : I.card ≤ Fintype.card V := Finset.card_le_univ I
  rw [hcompl, Fintype.card_coe]
  omega

/-- The graph code subspace `(graphCode G I).codeSubspace` has dimension `2 ^ |I|`
(`main.tex:190`). -/
theorem finrank_codeSubspace_graphCode {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (I : Finset V) :
    Module.finrank ℂ (graphCode G I).codeSubspace = 2 ^ I.card := by
  rw [StabilizerCode.finrank_codeSubspace, numLogicalQubits_graphCode]

/-- Every state in `(graphCode G I).codeSubspace` is of the form `graphStateWithInput G I ψ` for
some input state `ψ : QubitHilbert {v // v ∈ I}`. -/
theorem exists_graphStateWithInput_of_mem_codeSubspace {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (I : Finset V) {φ : QubitHilbert V}
    (hφ : φ ∈ (graphCode G I).codeSubspace) :
    ∃ ψ : QubitHilbert {v : V // v ∈ I}, graphStateWithInput G I ψ = φ := by
  let f : QubitHilbert {v : V // v ∈ I} →ₗ[ℂ] (graphCode G I).codeSubspace :=
    LinearMap.codRestrict (graphCode G I).codeSubspace (graphStateWithInput G I)
      (graphStateWithInput_mem_codeSubspace G I)
  have hfin_dom : Module.finrank ℂ (QubitHilbert {v : V // v ∈ I}) = 2 ^ I.card := by
    rw [finrank_euclideanSpace, Fintype.card_fun, ZMod.card, Fintype.card_coe]
  have hfin_cod : Module.finrank ℂ (graphCode G I).codeSubspace = 2 ^ I.card :=
    finrank_codeSubspace_graphCode G I
  have hinj : Function.Injective f := fun ψ₁ ψ₂ h ↦
    graphStateWithInput_injective G I (congrArg Subtype.val h)
  have hsurj : Function.Surjective f :=
    LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hfin_dom.trans hfin_cod.symm) |>.mp
      hinj
  obtain ⟨ψ, hψ⟩ := hsurj ⟨φ, hφ⟩
  exact ⟨ψ, congrArg Subtype.val hψ⟩

end Papers.arxiv_2401_10079
