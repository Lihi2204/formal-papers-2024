module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evagoras Stylianou, Vladimir Sidorenko,
   Christian Deppe, Holger Boche, "Minimal Trellises for non-Degenerate and Degenerate Decoding
   of Quantum Stabilizer Codes", arXiv:2410.07897 (v1), https://arxiv.org/abs/2410.07897v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07897.PauliStabilizer
public import Papers.arxiv_2410_07897.Trellis
public import Papers.arxiv_2410_07897.ChannelDecoding
public import Papers.arxiv_2410_07897.BCJRWolf
public import Papers.arxiv_2410_07897.MultiGoalTrellis
public import Papers.arxiv_2410_07897.ExtendedJointGenerator

import Mathlib.Tactic

/-!
# BCJR-Wolf Multi-Goal Trellis, Merged Coset Trellises, and DML Decoding

Formalizes Sections 5.4–5.5 (`sec:Wolf`, `eq:Wolf_bound`, `sec:merge`, and DML sum-product
correctness) of Stylianou, Sidorenko, Deppe, and Boche (`arXiv:2410.07897v1`):
- `bcjrMultiGoalTrellis`, `bcjrMultiGoalTrellis_presentsJointCode`,
  `bcjrMultiGoalTrellis_stabilizer_isMinimal`, and `wolf_bound_card_V`: BCJR-Wolf multi-goal
  trellis construction from check matrices and the Wolf state-complexity bound `|V_t| ≤ 2^(n + k)`.
- `cosetWedgeTrellis`, `algMerge_extendJointTrellis_isMinimal`, and
  `algMerge_extended_presentsJointCode`: root-merged coset trellises and twin merging to the
  unique minimal multi-goal trellis.
- `dml_sumProdDP_correct` and `dml_sumProdDP_of_isMinimalJoint`: correctness of forward
  sum-product dynamic programming for degenerate maximum-likelihood (DML) decoding.
-/

@[expose] public section

namespace Papers.arxiv_2410_07897

open Function

universe u u' v

/-! ## 1. BCJR-Wolf Multi-Goal Trellis and Wolf Bound (`sec:Wolf`, `eq:Wolf_bound`) -/

section BCJRMultiGoalAndWolfBound

/-- BCJR-Wolf multi-goal trellis for `(N, S)` (`sec:Wolf`, lines 917–920): restricts
`bcjrCompleteTrellis (Matrix.of (Fin.append H_S H_L))` to vertices whose final first `rS`
syndrome coordinates vanish. -/
noncomputable def bcjrMultiGoalTrellis {rS rL n : ℕ}
    (H_S : Matrix (Fin rS) (Fin n) Pauli1) (H_L : Matrix (Fin rL) (Fin n) Pauli1) :
    Trellis.{0, 0} n (fun _ ↦ Pauli1) :=
  let H_full := Matrix.of (Fin.append H_S H_L)
  { V := fun t ↦ { v : (bcjrCompleteTrellis H_full).V t //
      ∃ q : (bcjrCompleteTrellis H_full).Path,
        q.verts t = v ∧ ∀ i : Fin rS, (q.verts (Fin.last n)).1 (Fin.castAdd rL i) = 0 }
    fintypeV := fun _ ↦ @Subtype.fintype _ _ (Classical.decPred _) inferInstance
    decEqV := fun _ ↦ Classical.decEq _
    E := fun t ↦ by
      classical
      exact @Finset.filter _
        (fun e ↦ (e.1.1, e.2.1.1, e.2.2) ∈ (bcjrCompleteTrellis H_full).E t)
        inferInstance (@Finset.univ _ (@instFintypeProd _ _
          (@Subtype.fintype _ _ (Classical.decPred _) inferInstance)
          (@instFintypeProd _ _ (@Subtype.fintype _ _ (Classical.decPred _) inferInstance)
            inferInstance))) }

@[simp] theorem mem_bcjrMultiGoalTrellis_E {rS rL n : ℕ}
    (H_S : Matrix (Fin rS) (Fin n) Pauli1) (H_L : Matrix (Fin rL) (Fin n) Pauli1) {t : Fin n}
    {u : (bcjrMultiGoalTrellis H_S H_L).V t.castSucc}
    {v : (bcjrMultiGoalTrellis H_S H_L).V t.succ} {a : Pauli1} :
    (u, v, a) ∈ (bcjrMultiGoalTrellis H_S H_L).E t ↔
      (u.1, v.1, a) ∈ (bcjrCompleteTrellis (Matrix.of (Fin.append H_S H_L))).E t :=
  Finset.mem_filter.trans ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩

theorem bcjrMultiGoalTrellis_isRooted {rS rL n : ℕ}
    (H_S : Matrix (Fin rS) (Fin n) Pauli1) (H_L : Matrix (Fin rL) (Fin n) Pauli1) :
    Fintype.card ((bcjrMultiGoalTrellis H_S H_L).V 0) = 1 := by
  let H_full := Matrix.of (Fin.append H_S H_L)
  have _ := Fintype.card_le_one_iff_subsingleton.mp (bcjrCompleteTrellis_isRooted H_full).le
  let q₀ := bcjrCompletePathOfWord H_full 1
  have hq0 : ∀ i : Fin rS, (q₀.verts (Fin.last n)).1 (Fin.castAdd rL i) = 0 := fun i ↦ by
    rw [bcjrCompleteTrellis_path_last, bcjrCompletePathOfWord_word, matrixSyndrome_one]; rfl
  exact Fintype.card_eq_one_iff.mpr
    ⟨⟨q₀.verts 0, q₀, rfl, hq0⟩, fun _ ↦ Subtype.ext (Subsingleton.elim _ _)⟩

theorem bcjrMultiGoalTrellis_isReduced {rS rL n : ℕ}
    (H_S : Matrix (Fin rS) (Fin n) Pauli1) (H_L : Matrix (Fin rL) (Fin n) Pauli1) :
    (bcjrMultiGoalTrellis H_S H_L).IsReduced := fun _ v ↦
  let ⟨q, hqt, hq0⟩ := v.2
  ⟨⟨fun s ↦ ⟨q.verts s, q, rfl, hq0⟩, q.word,
    fun s ↦ (mem_bcjrMultiGoalTrellis_E H_S H_L).mpr (q.edge_mem s)⟩, Subtype.ext hqt⟩

theorem bcjrMultiGoalTrellis_isBiproper {rS rL n : ℕ}
    (H_S : Matrix (Fin rS) (Fin n) Pauli1) (H_L : Matrix (Fin rL) (Fin n) Pauli1) :
    (bcjrMultiGoalTrellis H_S H_L).IsBiproper :=
  have hB := bcjrCompleteTrellis_isBiproper (Matrix.of (Fin.append H_S H_L))
  ⟨fun t v _ _ a h1 h2 ↦ Subtype.ext (hB.1 t v.1 _ _ a
    ((mem_bcjrMultiGoalTrellis_E _ _).mp h1) ((mem_bcjrMultiGoalTrellis_E _ _).mp h2)),
   fun t _ _ v a h1 h2 ↦ Subtype.ext (hB.2 t _ _ v.1 a
    ((mem_bcjrMultiGoalTrellis_E _ _).mp h1) ((mem_bcjrMultiGoalTrellis_E _ _).mp h2))⟩

private lemma matrixSyndrome_append_castAdd {rS rL n : ℕ}
    (H_S : Matrix (Fin rS) (Fin n) Pauli1) (H_L : Matrix (Fin rL) (Fin n) Pauli1)
    (w : Fin n → Pauli1) (i : Fin rS) :
    matrixSyndrome (Matrix.of (Fin.append H_S H_L)) w (Fin.castAdd rL i) =
      matrixSyndrome H_S w i :=
  (matrixSyndrome_apply _ _ _).trans ((congrArg (pauliInner · w)
    (Fin.append_left (fun a b ↦ H_S a b) (fun a b ↦ H_L a b) i)).trans
    (matrixSyndrome_apply _ _ _).symm)

private lemma matrixSyndrome_append_natAdd {rS rL n : ℕ}
    (H_S : Matrix (Fin rS) (Fin n) Pauli1) (H_L : Matrix (Fin rL) (Fin n) Pauli1)
    (w : Fin n → Pauli1) (j : Fin rL) :
    matrixSyndrome (Matrix.of (Fin.append H_S H_L)) w (Fin.natAdd rS j) =
      matrixSyndrome H_L w j :=
  (matrixSyndrome_apply _ _ _).trans ((congrArg (pauliInner · w)
    (Fin.append_right (fun a b ↦ H_S a b) (fun a b ↦ H_L a b) j)).trans
    (matrixSyndrome_apply _ _ _).symm)

/-- When `H_S` checks `H`, `Matrix.of (Fin.append H_S H_L)` checks `H' ≤ H`, and `H`-syndromes
under `H_L` surject onto `Fin rL → ZMod 2`, `bcjrMultiGoalTrellis H_S H_L` presents
`subgroupJointCode hsub e` and is its unique minimal multi-goal trellis across all universes. -/
theorem bcjrMultiGoalTrellis_presentsJointCode {rS rL n m : ℕ}
    {H' H : Subgroup (Fin n → Pauli1)} (hsub : H' ≤ H) (e : Fin m ≃ (↥H ⧸ H'.subgroupOf H))
    (H_S : Matrix (Fin rS) (Fin n) Pauli1) (H_L : Matrix (Fin rL) (Fin n) Pauli1)
    (hN : {c | matrixSyndrome H_S c = 0} = (H : Set (Fin n → Pauli1)))
    (hS : {c | matrixSyndrome (Matrix.of (Fin.append H_S H_L)) c = 0} =
      (H' : Set (Fin n → Pauli1)))
    (hSurj : ∀ σ : Fin rL → ZMod 2, ∃ w ∈ H, matrixSyndrome H_L w = σ) :
    let T := bcjrMultiGoalTrellis H_S H_L
    let C := subgroupJointCode hsub e
    T.PresentsJointCode C ∧ T.IsMinimalJoint C ∧
      (∀ (T' : Trellis.{u', 0} n (fun _ ↦ Pauli1)), T'.IsMinimalJoint C →
        Nonempty (TrellisIso T T')) ∧
      ∀ (T' : Trellis.{u', 0} n (fun _ ↦ Pauli1)), T'.PresentsJointCode C →
        (∀ t, Fintype.card (T.V t) ≤ Fintype.card (T'.V t)) ∧ T.numVertices ≤ T'.numVertices ∧
        (∀ t, (T.E t).card ≤ (T'.E t).card) ∧ T.numEdges ≤ T'.numEdges ∧
        (T'.IsReduced → T.edgeVertexDiff ≤ T'.edgeVertexDiff) := by
  have hmemN {w} : matrixSyndrome H_S w = 0 ↔ w ∈ H := by
    simpa [SetLike.mem_coe] using Set.ext_iff.mp hN w
  have hmemS {w} : matrixSyndrome (Matrix.of (Fin.append H_S H_L)) w = 0 ↔ w ∈ H' := by
    simpa [SetLike.mem_coe] using Set.ext_iff.mp hS w
  let rep (i : Fin m) : Fin n → Pauli1 := (Quotient.out (e i)).1
  have hrep_H (i : Fin m) : rep i ∈ H := (Quotient.out (e i)).2
  have hrep_S0 (i : Fin m) : matrixSyndrome H_S (rep i) = 0 := hmemN.mpr (hrep_H i)
  have hfull_eq {w₁ w₂ : Fin n → Pauli1} (h1 : w₁ ∈ H) (h2 : w₂ ∈ H) :
      matrixSyndrome H_L w₁ = matrixSyndrome H_L w₂ ↔ ∃ h ∈ H', w₁ = w₂ * h := by
    rw [matrixSyndrome_eq_iff]; refine ⟨fun hL0 ↦ ⟨w₂ * w₁, hmemS.mp ?_, by
        rw [← mul_assoc, mul_self_effective, one_mul]⟩, fun ⟨h, hh, hw⟩ ↦ ?_⟩
    · ext k; induction k using Fin.addCases with
      | left i => rw [matrixSyndrome_append_castAdd, mul_comm, hmemN.mpr (H.mul_mem h1 h2)]; rfl
      | right j => rw [matrixSyndrome_append_natAdd, mul_comm, congrFun hL0 j]; rfl
    · have hS0 : matrixSyndrome (Matrix.of (Fin.append H_S H_L)) (w₁ * w₂) = 0 := by
        rw [hw, mul_comm w₂ h, mul_assoc, mul_self_effective, mul_one]; exact hmemS.mpr hh
      ext j; rw [← matrixSyndrome_append_natAdd H_S H_L, hS0]; rfl
  let gFun : Fin m → (bcjrMultiGoalTrellis H_S H_L).V (Fin.last n) := fun i ↦
    ⟨(bcjrCompletePathOfWord (Matrix.of (Fin.append H_S H_L)) (rep i)).verts (Fin.last n),
      bcjrCompletePathOfWord _ (rep i), rfl, fun s ↦ by
        rw [bcjrCompleteTrellis_path_last, bcjrCompletePathOfWord_word,
          matrixSyndrome_append_castAdd, hrep_S0 i, Pi.zero_apply]⟩
  have hgFun_val (i : Fin m) :
      (gFun i).1.1 = matrixSyndrome (Matrix.of (Fin.append H_S H_L)) (rep i) :=
    (bcjrCompleteTrellis_path_last _
      (bcjrCompletePathOfWord (Matrix.of (Fin.append H_S H_L)) (rep i))).trans
      (by rw [bcjrCompletePathOfWord_word])
  have hg_bij : Function.Bijective gFun := ⟨fun i₁ i₂ heq ↦ by
    obtain ⟨h, hh, he⟩ := (hfull_eq (hrep_H i₁) (hrep_H i₂)).mp (by
      ext j; have hv := congrFun (congrArg (fun x ↦ x.1.1) heq) (Fin.natAdd rS j)
      rwa [hgFun_val, hgFun_val, matrixSyndrome_append_natAdd,
        matrixSyndrome_append_natAdd] at hv)
    have hd : (Quotient.out (e i₂))⁻¹ * Quotient.out (e i₁) ∈ H'.subgroupOf H := by
      rw [Subgroup.mem_subgroupOf]; change (rep i₂)⁻¹ * rep i₁ ∈ H'
      rwa [he, show (rep i₂)⁻¹ = rep i₂ from funext fun _ ↦ Pauli1.inv_eq_self _,
        ← mul_assoc, mul_self_effective, one_mul]
    exact (e.injective ((Quotient.out_eq _).symm.trans
      ((QuotientGroup.eq.mpr hd).trans (Quotient.out_eq _)))).symm, fun v ↦ by
    obtain ⟨q, hqv, hq0⟩ := v.2; obtain ⟨w, hw, hwτ⟩ := hSurj (fun j ↦ v.1.1 (Fin.natAdd rS j))
    let i := e.symm (QuotientGroup.mk ⟨w, hw⟩)
    obtain ⟨_, hdiff2⟩ := subgroupJointCode_rep_diff hw (e.apply_symm_apply _).symm
    have hL_eq : matrixSyndrome H_L (rep i) = fun j ↦ v.1.1 (Fin.natAdd rS j) :=
      ((hfull_eq (hrep_H i) hw).mpr ⟨_, hdiff2, by dsimp [rep]; rw [mul_inv_cancel_left]⟩).trans
        hwτ
    refine ⟨i, Subtype.ext (Subtype.ext ?_)⟩; rw [hgFun_val]; ext k
    induction k using Fin.addCases with
    | left s =>
      rw [matrixSyndrome_append_castAdd, hrep_S0 i, Pi.zero_apply, ← hqv]; exact (hq0 s).symm
    | right j => rw [matrixSyndrome_append_natAdd, hL_eq]⟩
  have hP : (bcjrMultiGoalTrellis H_S H_L).PresentsJointCode (subgroupJointCode hsub e) := by
    refine ⟨bcjrMultiGoalTrellis_isRooted H_S H_L, Equiv.ofBijective gFun hg_bij, fun i ↦ ?_⟩
    ext c; rw [Trellis.mem_subtrellisGoal_code, mem_subgroupJointCode_iff]; constructor
    · rintro ⟨p, hp, rfl⟩
      let pc : (bcjrCompleteTrellis (Matrix.of (Fin.append H_S H_L))).Path :=
        ⟨fun t ↦ (p.verts t).1, p.word,
         fun t ↦ (mem_bcjrMultiGoalTrellis_E H_S H_L).mp (p.edge_mem t)⟩
      have hlast := (bcjrCompleteTrellis_path_last _ pc).symm.trans
        ((congrArg (fun x ↦ x.1.1) hp).trans (hgFun_val i))
      have hcH : p.word ∈ H := hmemN.mp (by
        ext s; rw [← matrixSyndrome_append_castAdd H_S H_L, hlast,
          matrixSyndrome_append_castAdd, hrep_S0 i])
      exact (hfull_eq hcH (hrep_H i)).mp (by
        ext j; rw [← matrixSyndrome_append_natAdd H_S H_L, hlast, matrixSyndrome_append_natAdd])
    · rintro ⟨h, hh, rfl⟩
      have hw_syn : matrixSyndrome (Matrix.of (Fin.append H_S H_L)) (rep i * h) =
          matrixSyndrome (Matrix.of (Fin.append H_S H_L)) (rep i) := by
        rw [matrixSyndrome_mul, hmemS.mpr hh, add_zero]
      let pc := bcjrCompletePathOfWord (Matrix.of (Fin.append H_S H_L)) (rep i * h)
      have hpc0 : ∀ s : Fin rS, (pc.verts (Fin.last n)).1 (Fin.castAdd rL s) = 0 := fun s ↦ by
        rw [bcjrCompleteTrellis_path_last, bcjrCompletePathOfWord_word, hw_syn,
          matrixSyndrome_append_castAdd, hrep_S0 i, Pi.zero_apply]
      refine ⟨⟨fun t ↦ ⟨pc.verts t, pc, rfl, hpc0⟩, rep i * h,
        fun t ↦ (mem_bcjrMultiGoalTrellis_E H_S H_L).mpr (pc.edge_mem t)⟩, ?_, rfl⟩
      apply Subtype.ext; apply Subtype.ext; change (pc.verts (Fin.last n)).1 = (gFun i).1.1
      rw [hgFun_val, ← hw_syn]; exact bcjrCompleteTrellis_path_last _ pc
  exact ⟨hP, isMinimalJoint_bundle hP (bcjrMultiGoalTrellis_isReduced H_S H_L)
    (bcjrMultiGoalTrellis_isBiproper H_S H_L)⟩

/-- **BCJR-Wolf multi-goal theorem for stabilizer codes (`sec:Wolf`)**: given logical generators
`G_L : Fin (2 * k) → Fin n → Pauli1` completing `C.effGen` to a generating set of `C.N_group`,
`bcjrMultiGoalTrellis (Matrix.of C.effGen) (Matrix.of G_L)` is the unique minimal reduced
biproper multi-goal trellis of `stabilizerJointCode C`. -/
theorem bcjrMultiGoalTrellis_stabilizer_isMinimal {n k : ℕ} (C : StabilizerCode n k)
    (G_L : Fin (2 * k) → Fin n → Pauli1)
    (hGen : Subgroup.closure (Set.range (Fin.append C.effGen G_L)) = C.N_group) :
    let T := bcjrMultiGoalTrellis (Matrix.of C.effGen) (Matrix.of G_L)
    T.PresentsJointCode (stabilizerJointCode C) ∧ T.IsMinimalJoint (stabilizerJointCode C) ∧
      (∀ (T' : Trellis.{u', 0} n (fun _ ↦ Pauli1)),
        T'.IsMinimalJoint (stabilizerJointCode C) → Nonempty (TrellisIso T T')) ∧
      ∀ (T' : Trellis.{u', 0} n (fun _ ↦ Pauli1)),
        T'.PresentsJointCode (stabilizerJointCode C) →
          (∀ t, Fintype.card (T.V t) ≤ Fintype.card (T'.V t)) ∧ T.numVertices ≤ T'.numVertices ∧
          (∀ t, (T.E t).card ≤ (T'.E t).card) ∧ T.numEdges ≤ T'.numEdges ∧
          (T'.IsReduced → T.edgeVertexDiff ≤ T'.edgeVertexDiff) := by
  have hN : {c | matrixSyndrome (Matrix.of C.effGen) c = 0} =
      (C.N_group : Set (Fin n → Pauli1)) := by
    ext c; change matrixSyndrome (Matrix.of C.effGen) c = 0 ↔ c ∈ C.N_group
    rw [← C.syndrome_eq_zero_iff_mem_N_group]; constructor <;> intro h <;> ext i
    · exact (matrixSyndrome_apply (Matrix.of C.effGen) c i).symm.trans (congrFun h i)
    · exact (matrixSyndrome_apply (Matrix.of C.effGen) c i).trans (congrFun h i)
  have hS_iff (c : Fin n → Pauli1) :
      matrixSyndrome (Matrix.of (Fin.append (Matrix.of C.effGen) (Matrix.of G_L))) c = 0 ↔
        c ∈ C.S_group := by
    have hspan : C.N_eff = Submodule.span (ZMod 2)
        (Set.range fun r ↦ phaseVecEquiv n (Fin.append C.effGen G_L r)) := by
      have hm := congrArg phaseSubmodule hGen
      have hN_sub : phaseSubmodule C.N_group = C.N_eff := phaseSubmodule_pauliSubgroup C.N_eff
      rw [phaseSubmodule_closure, hN_sub, ← Set.range_comp] at hm
      exact hm.symm
    have hdual : c ∈ C.S_group ↔ phaseVecEquiv n c ∈ TauCeti.symplecticDual C.N_eff := by
      have hsub : c ∈ C.S_group ↔ phaseVecEquiv n c ∈ C.S_eff := by
        nth_rw 1 [← pauliSubgroup_phaseSubmodule C.S_group]; rfl
      have hS_dual : C.S_eff = TauCeti.symplecticDual C.N_eff :=
        (TauCeti.symplecticDual_symplecticDual C.S_eff).symm
      rw [hsub, hS_dual]
    rw [hdual, hspan, TauCeti.mem_symplecticDual]; constructor
    · intro h0 u hu
      induction hu using Submodule.span_induction with
      | mem _ hx =>
        obtain ⟨r, rfl⟩ := hx; rw [← pauliInner_eq_symplecticForm]
        have hr := congrFun h0 r
        rw [matrixSyndrome_apply] at hr
        rwa [show (Matrix.of (Fin.append (Matrix.of C.effGen) (Matrix.of G_L))) r =
            Fin.append C.effGen G_L r from by
          ext j; induction r using Fin.addCases <;> rfl] at hr
      | zero => simp
      | add _ _ _ _ ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
      | smul _ _ _ hx => rw [map_smul, LinearMap.smul_apply, hx, smul_zero]
    · intro h; ext r; rw [Pi.zero_apply, matrixSyndrome_apply]
      rw [show (Matrix.of (Fin.append (Matrix.of C.effGen) (Matrix.of G_L))) r =
          Fin.append C.effGen G_L r from by ext j; induction r using Fin.addCases <;> rfl,
        pauliInner_eq_symplecticForm]
      exact h _ (Submodule.subset_span ⟨r, rfl⟩)
  have hS : {c | matrixSyndrome (Matrix.of (Fin.append (Matrix.of C.effGen) (Matrix.of G_L))) c =
      0} = (C.S_group : Set (Fin n → Pauli1)) := Set.ext hS_iff
  have hSurj : ∀ σ : Fin (2 * k) → ZMod 2,
      ∃ w ∈ C.N_group, matrixSyndrome (Matrix.of G_L) w = σ := by
    let L : ((Fin n → ZMod 2) × (Fin n → ZMod 2)) →ₗ[ZMod 2]
        (Fin ((n - k) + 2 * k) → ZMod 2) :=
      { toFun := fun p r ↦ TauCeti.symplecticForm
          (phaseVecEquiv n (Fin.append C.effGen G_L r)) p
        map_add' := fun p q ↦ by ext r; simp [TauCeti.symplecticForm_apply, dotProduct_add]; ring
        map_smul' := fun c p ↦ by ext r; simp }
    have hL (v : Fin n → Pauli1) : L (phaseVecEquiv n v) =
        matrixSyndrome (Matrix.of (Fin.append (Matrix.of C.effGen) (Matrix.of G_L))) v := by
      ext r; dsimp only [L]; rw [matrixSyndrome_apply, pauliInner_eq_symplecticForm]
      congr 1
    have hker : LinearMap.ker L = C.S_eff := by
      ext p; rw [LinearMap.mem_ker]; nth_rw 1 [← (phaseVecEquiv n).apply_symm_apply p]
      rw [hL, hS_iff]; rfl
    have hrn := L.finrank_range_add_finrank_ker
    rw [hker, C.finrank_S_eff, Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin] at hrn
    have htop : LinearMap.range L = ⊤ := Submodule.eq_top_of_finrank_eq (by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]; have hk := C.hk; omega)
    intro σ
    obtain ⟨p, hp⟩ := htop ▸ Submodule.mem_top (R := ZMod 2) (x := Fin.append 0 σ)
    refine ⟨(phaseVecEquiv n).symm p, ?_, ?_⟩
    · rw [← C.syndrome_eq_zero_iff_mem_N_group]; ext i
      have hi := congrFun hp (Fin.castAdd (2 * k) i)
      rw [← (phaseVecEquiv n).apply_symm_apply p, hL, matrixSyndrome_append_castAdd,
        matrixSyndrome_apply, Fin.append_left] at hi
      exact hi
    · ext j; have hj := congrFun hp (Fin.natAdd (n - k) j)
      rw [← (phaseVecEquiv n).apply_symm_apply p, hL, matrixSyndrome_append_natAdd] at hj
      simpa using hj
  exact bcjrMultiGoalTrellis_presentsJointCode C.S_group_le_N_group (stabilizerQuotientEquiv C)
    (Matrix.of C.effGen) (Matrix.of G_L) hN hS hSurj

/-- Layer vertex cardinality of `bcjrMultiGoalTrellis H_S H_L` is at most `2 ^ (rS + rL)`. -/
theorem bcjrMultiGoalTrellis_card_V_le {rS rL n : ℕ}
    (H_S : Matrix (Fin rS) (Fin n) Pauli1) (H_L : Matrix (Fin rL) (Fin n) Pauli1)
    (t : Fin (n + 1)) :
    Fintype.card ((bcjrMultiGoalTrellis H_S H_L).V t) ≤ 2 ^ (rS + rL) :=
  (Fintype.card_le_of_injective (fun v : (bcjrMultiGoalTrellis H_S H_L).V t ↦ v.1.1)
    fun _ _ h ↦ Subtype.ext (Subtype.ext h)).trans_eq
    (by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin])

/-- Any reduced one-to-one multi-goal trellis presenting `stabilizerJointCode C` satisfies
`Fintype.card (T.V t) ≤ 2 ^ (n + k)`. -/
theorem wolf_bound_card_V_of_isReduced_isOneToOne {n k : ℕ} (C : StabilizerCode n k)
    {T : Trellis.{u, 0} n (fun _ ↦ Pauli1)} (hP : T.PresentsJointCode (stabilizerJointCode C))
    (hR : T.IsReduced) (h1to1 : T.IsOneToOne) (t : Fin (n + 1)) :
    Fintype.card (T.V t) ≤ 2 ^ (n + k) := by
  classical
  have _ : Finite ↥C.N_group := Nat.finite_of_card_ne_zero (by rw [C.natCard_N_group]; positivity)
  let _ := Fintype.ofFinite ↥C.N_group
  let f : T.V t → ↥C.N_group := fun v ↦ ⟨(Classical.choose (hR t v)).word, by
    have hc : (Classical.choose (hR t v)).word ∈ T.code := ⟨_, rfl⟩
    rwa [hP.code_eq_union, stabilizerJointCode_union, SetLike.mem_coe] at hc⟩
  have hinj : Function.Injective f := fun v₁ v₂ h ↦ by
    have hp := congrArg (fun p : T.Path ↦ p.verts t) (h1to1 (congrArg Subtype.val h))
    rwa [Classical.choose_spec (hR t v₁), Classical.choose_spec (hR t v₂)] at hp
  exact (Fintype.card_le_of_injective f hinj).trans_eq
    ((Nat.card_eq_fintype_card).symm.trans C.natCard_N_group)

/-- **Wolf bound (`eq:Wolf_bound`, line 929)**: every minimal multi-goal trellis `T` of `(N, S)`
satisfies `Fintype.card (T.V t) ≤ 2 ^ (n + k)` at every depth `t`. -/
theorem wolf_bound_card_V {n k : ℕ} (C : StabilizerCode n k)
    {T : Trellis.{u, 0} n (fun _ ↦ Pauli1)} (hMin : T.IsMinimalJoint (stabilizerJointCode C))
    (t : Fin (n + 1)) : Fintype.card (T.V t) ≤ 2 ^ (n + k) := by
  have hm := jointCanonicalTrellis_stabilizer_isMinimal.{u} C
  obtain ⟨iso⟩ := hm.2.2.2.2.1 T hMin
  exact wolf_bound_card_V_of_isReduced_isOneToOne C hMin.1 (iso.isReduced_iff.mp hm.2.1)
    (Trellis.isOneToOne_of_card_V_zero_isRightProper
      hMin.1.1 (iso.isBiproper_iff.mp hm.2.2.1).1) t

theorem wolf_bound_card_V_of_isReduced_isBiproper {n k : ℕ} (C : StabilizerCode n k)
    {T : Trellis.{u, 0} n (fun _ ↦ Pauli1)} (hP : T.PresentsJointCode (stabilizerJointCode C))
    (hR : T.IsReduced) (hB : T.IsBiproper) (t : Fin (n + 1)) :
    Fintype.card (T.V t) ≤ 2 ^ (n + k) :=
  wolf_bound_card_V_of_isReduced_isOneToOne C hP hR
    (Trellis.isOneToOne_of_card_V_zero_isRightProper hP.1 hB.1) t

end BCJRMultiGoalAndWolfBound

/-! ## 2. Merged Coset Trellises (`sec:merge`) and DML Sum-Product Decoding -/

section MergedCosetsAndDML

/-- Vertex type of the root-merged coset wedge trellis: shared root at depth `0`,
disjoint coset-indexed copies `Fin m × T_S.V t` at depth `t > 0`. -/
def cosetWedgeVert {n : ℕ} {A : Fin n → Type v} (T_S : Trellis.{u, v} n A) (m : ℕ)
    (t : Fin (n + 1)) : Type u :=
  if t.1 = 0 then ULift.{u} Unit else Fin m × T_S.V t

/-- Identification of `cosetWedgeVert T_S m t` at `t = 0` with `ULift Unit`. -/
def cosetWedgeVertZeroEquiv {n : ℕ} {A : Fin n → Type v} (T_S : Trellis.{u, v} n A) (m : ℕ)
    {t : Fin (n + 1)} (ht : t.1 = 0) : cosetWedgeVert T_S m t ≃ ULift.{u} Unit :=
  Equiv.cast (ite_eq_left_of_eq_true (ULift.{u} Unit) (Fin m × T_S.V t) (eq_true ht))

/-- Identification of `cosetWedgeVert T_S m t` at `t > 0` with `Fin m × T_S.V t`. -/
def cosetWedgeVertPosEquiv {n : ℕ} {A : Fin n → Type v} (T_S : Trellis.{u, v} n A) (m : ℕ)
    {t : Fin (n + 1)} (ht : t.1 ≠ 0) : cosetWedgeVert T_S m t ≃ Fin m × T_S.V t :=
  Equiv.cast (ite_eq_right_of_eq_false (ULift.{u} Unit) (Fin m × T_S.V t) (eq_false ht))

instance instFintypeCosetWedgeVert {n : ℕ} {A : Fin n → Type v} (T_S : Trellis.{u, v} n A)
    (m : ℕ) (t : Fin (n + 1)) : Fintype (cosetWedgeVert T_S m t) :=
  if ht : t.1 = 0 then Fintype.ofEquiv (ULift.{u} Unit) (cosetWedgeVertZeroEquiv T_S m ht).symm
  else Fintype.ofEquiv (Fin m × T_S.V t) (cosetWedgeVertPosEquiv T_S m ht).symm

/-- Non-minimal multi-goal trellis obtained by relabeling `T_S` by each coset representative
`ℓ i` and merging all `m` root vertices at layer `0` (`sec:merge`, line 950). -/
noncomputable def cosetWedgeTrellis {n m : ℕ} (T_S : Trellis.{u, 0} n (fun _ ↦ Pauli1))
    (ℓ : Fin m → Fin n → Pauli1) : Trellis.{u, 0} n (fun _ ↦ Pauli1) where
  V := cosetWedgeVert T_S m; fintypeV _ := inferInstance
  decEqV _ := by classical exact Classical.decEq _
  E t := by
    classical
    exact Finset.univ.filter fun e ↦
      let ew := cosetWedgeVertPosEquiv T_S m (t := t.succ) (by simp) e.2.1
      if ht : t.1 = 0 then
        ∃ u₀ : T_S.V t.castSucc, (u₀, ew.2, (ℓ ew.1 t)⁻¹ * e.2.2) ∈ T_S.E t
      else
        let eu := cosetWedgeVertPosEquiv T_S m (t := t.castSucc) ht e.1
        eu.1 = ew.1 ∧ (eu.2, ew.2, (ℓ eu.1 t)⁻¹ * e.2.2) ∈ T_S.E t

private lemma mem_cosetWedgeTrellis_E {n m : ℕ} {T_S : Trellis.{u, 0} n (fun _ ↦ Pauli1)}
    {ℓ : Fin m → Fin n → Pauli1} {t : Fin n}
    {u : (cosetWedgeTrellis T_S ℓ).V t.castSucc} {w : (cosetWedgeTrellis T_S ℓ).V t.succ}
    {a : Pauli1} :
    (u, w, a) ∈ (cosetWedgeTrellis T_S ℓ).E t ↔
      let ew := cosetWedgeVertPosEquiv T_S m (t := t.succ) (by simp) w
      if ht : t.1 = 0 then ∃ u₀ : T_S.V t.castSucc, (u₀, ew.2, (ℓ ew.1 t)⁻¹ * a) ∈ T_S.E t
      else
        let eu := cosetWedgeVertPosEquiv T_S m (t := t.castSucc) ht u
        eu.1 = ew.1 ∧ (eu.2, ew.2, (ℓ eu.1 t)⁻¹ * a) ∈ T_S.E t :=
  (Finset.mem_filter (a := (u, w, a))).trans (and_iff_right (Finset.mem_univ _))

lemma mem_cosetWedgeTrellis_E_zero {n m : ℕ} {T_S : Trellis.{u, 0} n (fun _ ↦ Pauli1)}
    {ℓ : Fin m → Fin n → Pauli1} {t : Fin n} (ht : t.1 = 0)
    {u : (cosetWedgeTrellis T_S ℓ).V t.castSucc} {w : (cosetWedgeTrellis T_S ℓ).V t.succ}
    {a : Pauli1} :
    (u, w, a) ∈ (cosetWedgeTrellis T_S ℓ).E t ↔
      let ew := cosetWedgeVertPosEquiv T_S m (t := t.succ) (by simp) w
      ∃ u₀ : T_S.V t.castSucc, (u₀, ew.2, (ℓ ew.1 t)⁻¹ * a) ∈ T_S.E t :=
  mem_cosetWedgeTrellis_E.trans (by simp [ht])

lemma mem_cosetWedgeTrellis_E_pos {n m : ℕ} {T_S : Trellis.{u, 0} n (fun _ ↦ Pauli1)}
    {ℓ : Fin m → Fin n → Pauli1} {t : Fin n} (ht : t.1 ≠ 0)
    {u : (cosetWedgeTrellis T_S ℓ).V t.castSucc} {w : (cosetWedgeTrellis T_S ℓ).V t.succ}
    {a : Pauli1} :
    (u, w, a) ∈ (cosetWedgeTrellis T_S ℓ).E t ↔
      let eu := cosetWedgeVertPosEquiv T_S m (t := t.castSucc) ht u
      let ew := cosetWedgeVertPosEquiv T_S m (t := t.succ) (by simp) w
      eu.1 = ew.1 ∧ (eu.2, ew.2, (ℓ eu.1 t)⁻¹ * a) ∈ T_S.E t :=
  mem_cosetWedgeTrellis_E.trans (by simp [ht])

private def liftCosetPath {n m : ℕ} {T_S : Trellis.{u, 0} n (fun _ ↦ Pauli1)}
    (ℓ : Fin m → Fin n → Pauli1) (i : Fin m) (p : T_S.Path) :
    (cosetWedgeTrellis T_S ℓ).Path where
  verts t := if ht : t.1 = 0 then (cosetWedgeVertZeroEquiv T_S m ht).symm (ULift.up ())
    else (cosetWedgeVertPosEquiv T_S m ht).symm (i, p.verts t)
  word t := ℓ i t * p.word t
  edge_mem t := by
    have hsucc : t.succ.1 ≠ 0 := by simp
    by_cases ht : t.1 = 0
    · rw [mem_cosetWedgeTrellis_E_zero ht]; refine ⟨p.verts t.castSucc, ?_⟩
      change (p.verts t.castSucc,
        (cosetWedgeVertPosEquiv T_S m hsucc (dite _ _ _)).2, _) ∈ T_S.E t
      simp only [hsucc, ↓reduceDIte, Equiv.apply_symm_apply, inv_mul_cancel_left]
      exact p.edge_mem t
    · rw [mem_cosetWedgeTrellis_E_pos ht]
      have hcast : t.castSucc.1 ≠ 0 := ht
      change (cosetWedgeVertPosEquiv T_S m hcast (dite _ _ _)).1 =
          (cosetWedgeVertPosEquiv T_S m hsucc (dite _ _ _)).1 ∧ _
      simp only [hcast, hsucc, ↓reduceDIte, Equiv.apply_symm_apply, true_and, inv_mul_cancel_left]
      exact p.edge_mem t

theorem cosetWedgeTrellis_isRooted {n m : ℕ} (T_S : Trellis.{u, 0} n (fun _ ↦ Pauli1))
    (ℓ : Fin m → Fin n → Pauli1) : Fintype.card ((cosetWedgeTrellis T_S ℓ).V 0) = 1 :=
  (Fintype.card_congr (cosetWedgeVertZeroEquiv T_S m (t := 0) rfl)).trans (by simp)

theorem cosetWedgeTrellis_isReduced {n m : ℕ} {T_S : Trellis.{u, 0} n (fun _ ↦ Pauli1)}
    (hS : T_S.IsSimple) (hR : T_S.IsReduced) (hm : 0 < m) (ℓ : Fin m → Fin n → Pauli1) :
    (cosetWedgeTrellis T_S ℓ).IsReduced := by
  intro t v; by_cases ht : t.1 = 0
  · obtain ⟨v₀⟩ := T_S.nonempty_V_zero hS; obtain ⟨p, _⟩ := hR 0 v₀
    exact ⟨liftCosetPath ℓ ⟨0, hm⟩ p,
      (cosetWedgeVertZeroEquiv T_S m ht).injective (Subsingleton.elim _ _)⟩
  · rcases hv : cosetWedgeVertPosEquiv T_S m ht v with ⟨i, v'⟩; obtain ⟨p, hp⟩ := hR t v'
    refine ⟨liftCosetPath ℓ i p, (cosetWedgeVertPosEquiv T_S m ht).injective ?_⟩
    change cosetWedgeVertPosEquiv T_S m ht (dite _ _ _) = _
    simp only [ht, ↓reduceDIte, Equiv.apply_symm_apply, hv]; exact Prod.ext rfl hp

/-- When `T_S` presents `S` and `0 < n ∨ m = 1`, `cosetWedgeTrellis T_S ℓ` presents
`fun i ↦ cosetMul (ℓ i) S`. -/
theorem cosetWedgeTrellis_presentsJointCode {n m : ℕ} {T_S : Trellis.{u, 0} n (fun _ ↦ Pauli1)}
    {S : Set (Fin n → Pauli1)} (hP : T_S.PresentsCode S)
    (hn_or : 0 < n ∨ m = 1) (ℓ : Fin m → Fin n → Pauli1) :
    (cosetWedgeTrellis T_S ℓ).PresentsJointCode (fun i ↦ cosetMul (ℓ i) S) := by
  refine ⟨cosetWedgeTrellis_isRooted T_S ℓ, ?_⟩
  by_cases hn : 0 < n
  · have hlast : (Fin.last n).1 ≠ 0 := by simp; omega
    have _ := T_S.subsingleton_V_last hP.1
    obtain ⟨v_last⟩ := Fintype.card_pos_iff.mp (by rw [hP.1.2]; omega :
      0 < Fintype.card (T_S.V (Fin.last n)))
    let e : Fin m ≃ (cosetWedgeTrellis T_S ℓ).V (Fin.last n) :=
      { toFun := fun i ↦ (cosetWedgeVertPosEquiv T_S m hlast).symm (i, v_last)
        invFun := fun v ↦ (cosetWedgeVertPosEquiv T_S m hlast v).1
        left_inv := fun i ↦ by simp
        right_inv := fun v ↦ (cosetWedgeVertPosEquiv T_S m hlast).injective (by
          rw [Equiv.apply_symm_apply]; exact Prod.ext rfl (Subsingleton.elim _ _)) }
    have he_eq (i : Fin m) : cosetWedgeVertPosEquiv T_S m hlast (e i) = (i, v_last) :=
      (cosetWedgeVertPosEquiv T_S m hlast).apply_symm_apply (i, v_last)
    refine ⟨e, fun i ↦ ?_⟩; ext c
    rw [Trellis.mem_subtrellisGoal_code, mem_cosetMul_iff]; constructor
    · rintro ⟨q, hqv, rfl⟩
      have hidx d (t : Fin (n + 1)) (hd : n - t.1 = d) : ∀ ht : t.1 ≠ 0,
          (cosetWedgeVertPosEquiv T_S m ht (q.verts t)).1 = i := by
        induction d generalizing t with
        | zero =>
          intro ht; obtain rfl : t = Fin.last n := Fin.ext (by have := t.2; simp; omega)
          rw [Subsingleton.elim ht hlast]
          exact (congrArg (fun x ↦ (cosetWedgeVertPosEquiv T_S m hlast x).1) hqv).trans
            (congrArg Prod.fst (he_eq i))
        | succ d ih =>
          intro ht; let s : Fin n := ⟨t.1, by have := t.2; omega⟩
          exact ((mem_cosetWedgeTrellis_E_pos (t := s) ht).mp (q.edge_mem s)).1.trans
            (ih s.succ (by simp [s]; omega) (by simp))
      have _ := T_S.subsingleton_V_zero hP.1; obtain ⟨v₀⟩ := T_S.nonempty_V_zero hP.1
      let vs (t : Fin (n + 1)) : T_S.V t :=
        if ht : t.1 = 0 then (Fin.ext ht.symm : (0 : Fin (n + 1)) = t) ▸ v₀
        else (cosetWedgeVertPosEquiv T_S m ht (q.verts t)).2
      refine ⟨fun t ↦ (ℓ i t)⁻¹ * q.word t, ?_, funext fun t ↦ by simp [← mul_assoc]⟩
      rw [← hP.2, Trellis.mem_code_iff]; refine ⟨⟨vs, _, fun t ↦ ?_⟩, rfl⟩
      by_cases ht : t.1 = 0
      · obtain rfl : t = ⟨0, hn⟩ := Fin.ext ht
        obtain ⟨u₀, hu₀⟩ := (mem_cosetWedgeTrellis_E_zero ht).mp (q.edge_mem ⟨0, hn⟩)
        have hidx1 := hidx (n - (⟨0, hn⟩ : Fin n).succ.1) (⟨0, hn⟩ : Fin n).succ rfl (by simp)
        simp only [vs, Fin.val_castSucc, ↓reduceDIte, Fin.val_succ, Nat.succ_ne_zero, hidx1]
          at hu₀ ⊢
        rwa [Subsingleton.elim v₀ u₀]
      · have he := (mem_cosetWedgeTrellis_E_pos ht).mp (q.edge_mem t)
        have hid := hidx (n - t.castSucc.1) t.castSucc rfl ht
        simp only [vs, Fin.val_castSucc, ht, ↓reduceDIte, Fin.val_succ, Nat.succ_ne_zero]
        rw [← hid]; exact he.2
    · rintro ⟨s, hs, rfl⟩; rw [← hP.2, Trellis.mem_code_iff] at hs; obtain ⟨p, rfl⟩ := hs
      refine ⟨liftCosetPath ℓ i p, (cosetWedgeVertPosEquiv T_S m hlast).injective ?_, rfl⟩
      change cosetWedgeVertPosEquiv T_S m hlast (dite _ _ _) =
        cosetWedgeVertPosEquiv T_S m hlast (e i)
      simp only [hlast, ↓reduceDIte, Equiv.apply_symm_apply]
      refine Eq.trans ?_ (he_eq i).symm; exact Prod.ext rfl (Subsingleton.elim _ _)
  · obtain rfl : n = 0 := by omega
    have hm1 : m = 1 := hn_or.resolve_left hn
    let e : Fin m ≃ (cosetWedgeTrellis T_S ℓ).V (Fin.last 0) :=
      (Equiv.cast (congrArg Fin hm1)).trans
        { toFun := fun _ ↦ (cosetWedgeVertZeroEquiv T_S m (t := 0) rfl).symm (ULift.up ())
          invFun := fun _ ↦ 0, left_inv := fun _ ↦ Fin.ext (by omega)
          right_inv := fun _ ↦ (cosetWedgeVertZeroEquiv T_S m (t := 0) rfl).injective
            (Subsingleton.elim _ _) }
    refine ⟨e, fun i ↦ ?_⟩; ext c
    rw [Trellis.mem_subtrellisGoal_code, mem_cosetMul_iff,
      show c = 1 from funext fun x ↦ Fin.elim0 x]
    refine ⟨fun _ ↦ ⟨1, ?_, funext fun x ↦ Fin.elim0 x⟩, fun _ ↦
      ⟨⟨fun t ↦ (Fin.ext (by omega) : Fin.last 0 = t) ▸ e i, finZeroElim, finZeroElim⟩,
       rfl, funext fun x ↦ Fin.elim0 x⟩⟩
    obtain ⟨v₀⟩ := T_S.nonempty_V_zero hP.1; rw [← hP.2, Trellis.mem_code_iff]
    exact ⟨⟨fun t ↦ (Fin.ext (by omega) : (0 : Fin 1) = t) ▸ v₀, finZeroElim, finZeroElim⟩,
      funext fun x ↦ Fin.elim0 x⟩

/-- General multi-goal twin-merging theorem: for any reduced presentation `T₀` of a nonempty,
pairwise disjoint rectangular joint code `C`,
`initSections (Trellis.algMerge (extendJointTrellis T₀ C hP₀))`
is the unique minimal reduced biproper multi-goal trellis of `C`. -/
theorem algMerge_extendJointTrellis_isMinimal {n m : ℕ} {A : Fin n → Type v} [∀ t, Finite (A t)]
    {C : JointCode n A m} (hne : ∀ i, (C i).Nonempty) (hdisj : Pairwise (Disjoint on C))
    (hRect : IsRectangularJointCode C) {T₀ : Trellis.{u, v} n A}
    (hP₀ : T₀.PresentsJointCode C) (hR₀ : T₀.IsReduced) :
    let T := initSections (Trellis.algMerge (extendJointTrellis T₀ C hP₀))
    T.PresentsJointCode C ∧ T.IsReduced ∧ T.IsBiproper ∧ T.IsMinimalJoint C ∧
      (∀ (T' : Trellis.{u', v} n A), T'.IsMinimalJoint C → Nonempty (TrellisIso T T')) ∧
      ∀ (T' : Trellis.{u', v} n A), T'.PresentsJointCode C →
        (∀ t, Fintype.card (T.V t) ≤ Fintype.card (T'.V t)) ∧ T.numVertices ≤ T'.numVertices ∧
        (∀ t, (T.E t).card ≤ (T'.E t).card) ∧ T.numEdges ≤ T'.numEdges ∧
        (T'.IsReduced → T.edgeVertexDiff ≤ T'.edgeVertexDiff) := by
  let Te := extendJointTrellis T₀ C hP₀
  obtain ⟨hPm, hRm⟩ := Trellis.algMerge_presentsCode_isReduced hRect
    (extendJointTrellis_presentsCode T₀ C hP₀) ((extendJointTrellis_isReduced T₀ C hP₀).mpr hR₀)
  obtain ⟨_, hP, hR, hB, _, _⟩ := initSections_presentsJointCode hne hdisj hPm hRm
    (Trellis.algMerge_isBiproper Te)
  exact ⟨hP, hR, hB, isMinimalJoint_bundle hP hR hB⟩

/-- **Merged coset trellis theorem (§5.5, line 950)**: merging the roots of `m` coset-relabeled
copies of a reduced simple trellis `T_S` presenting `H' ≤ H`, applying `algMerge` to its
extension, and truncating via `initSections` yields the unique minimal multi-goal trellis. -/
theorem algMerge_extended_presentsJointCode {n m : ℕ} {H' H : Subgroup (Fin n → Pauli1)}
    (hsub : H' ≤ H) (e : Fin m ≃ (↥H ⧸ H'.subgroupOf H))
    {T_S : Trellis.{u, 0} n (fun _ ↦ Pauli1)}
    (hP_S : T_S.PresentsCode (H' : Set (Fin n → Pauli1))) (hR_S : T_S.IsReduced) :
    let ℓ : Fin m → Fin n → Pauli1 := fun i ↦ (Quotient.out (e i)).1
    let C := subgroupJointCode hsub e
    let T₀ := cosetWedgeTrellis T_S ℓ
    let hP₀ : T₀.PresentsJointCode C := by
      have hm := subgroupJointCode_pos e
      have hn_or : 0 < n ∨ m = 1 := by
        by_cases hn : 0 < n
        · exact Or.inl hn
        · right; have hdisj := subgroupJointCode_disjoint hsub e
          have _ : Subsingleton (Fin m) := ⟨fun i j ↦ by
            by_contra hij
            have hmem (k : Fin m) : (1 : Fin n → Pauli1) ∈ subgroupJointCode hsub e k := by
              obtain ⟨w, hw⟩ := subgroupJointCode_nonempty hsub e k
              rwa [show w = 1 from funext fun x ↦ Fin.elim0 (Fin.cast (by omega) x)] at hw
            exact (Set.disjoint_left.mp (hdisj hij)) (hmem i) (hmem j)⟩
          exact Fintype.card_fin m ▸
            Fintype.card_eq_one_iff.mpr ⟨(⟨0, hm⟩ : Fin m), fun _ ↦ Subsingleton.elim _ _⟩
      have hp := cosetWedgeTrellis_presentsJointCode hP_S hn_or ℓ
      rwa [show (fun i ↦ cosetMul (ℓ i) (H' : Set (Fin n → Pauli1))) = C from
        funext fun i ↦ (subgroupJointCode_eq_cosetMul hsub e i).symm] at hp
    let T := initSections (Trellis.algMerge (extendJointTrellis T₀ C hP₀))
    T.PresentsJointCode C ∧ T.IsReduced ∧ T.IsBiproper ∧ T.IsMinimalJoint C ∧
      (∀ (T' : Trellis.{u', 0} n (fun _ ↦ Pauli1)), T'.IsMinimalJoint C →
        Nonempty (TrellisIso T T')) := by
  intro ℓ C T₀ hP₀ T
  have hm_res := algMerge_extendJointTrellis_isMinimal (subgroupJointCode_nonempty hsub e)
    (subgroupJointCode_disjoint hsub e) (isRectangularJointCode_subgroupJointCode hsub e) hP₀
    (cosetWedgeTrellis_isReduced hP_S.1 hR_S (subgroupJointCode_pos e) ℓ)
  exact ⟨hm_res.1, hm_res.2.1, hm_res.2.2.1, hm_res.2.2.2.1, hm_res.2.2.2.2.1⟩

/-- **DML sum-product decoding correctness (eq. 379–380)**: forward sum-product DP on any
rooted right-proper multi-goal trellis `T` presenting `stabilizerJointCode C` with shifted weights
`p (ρ t * a)` computes at goal `e i` the total channel probability of `ρ * ℓ_i * S`. -/
theorem dml_sumProdDP_correct {n k : ℕ} (C : StabilizerCode n k) (p : Pauli1 → ℝ)
    (ρ : Fin n → Pauli1) {T : Trellis.{u, 0} n (fun _ ↦ Pauli1)}
    (hRoot : Fintype.card (T.V 0) = 1) (hRight : T.IsRightProper)
    (e : Fin (2 ^ (2 * k)) ≃ T.V (Fin.last n))
    (he : ∀ j, (T.subtrellisGoal (e j)).code = stabilizerJointCode C j)
    (i : Fin (2 ^ (2 * k))) [DecidablePred (· ∈ cosetMul ρ (stabilizerJointCode C i))] :
    sumProdDP T (fun t a ↦ p (ρ t * a)) n le_rfl (e i) =
      ∑ u ∈ Finset.univ.filter (· ∈ cosetMul ρ (stabilizerJointCode C i)), channelProb p u := by
  classical
  have hC : ∀ c, c ∈ stabilizerJointCode C i ↔
      ∃ q : T.Path, q.verts (Fin.last n) = e i ∧ q.word = c := fun c ↦ by
    rw [← he i, Trellis.mem_subtrellisGoal_code]
  rw [sumProdDP_eq_sum_codewords hRoot hRight (fun t a ↦ p (ρ t * a)) (e i) _ hC]
  have hsum_eq :
      (∑ c ∈ Finset.univ.filter (· ∈ stabilizerJointCode C i), ∏ t : Fin n, p (ρ t * c t)) =
      (∑ c ∈ Finset.univ.filter (· ∈ cosetMul (stabilizerRep C i) (C.S_group : Set _)),
        ∏ t : Fin n, p (ρ t * c t)) :=
    Finset.sum_congr (by ext c; simp [stabilizerJointCode_eq_cosetMul]) fun _ _ ↦ rfl
  rw [hsum_eq, ← sum_cosetMul_channelProb C p ρ (stabilizerRep C i)]
  exact Finset.sum_congr (by ext u; simp [stabilizerJointCode_eq_cosetMul]) fun _ _ ↦ by
    rw [channelProb_def]

/-- Specialization of `dml_sumProdDP_correct` to any minimal multi-goal trellis `T` presenting
`stabilizerJointCode C`. -/
theorem dml_sumProdDP_of_isMinimalJoint {n k : ℕ} (C : StabilizerCode n k) (p : Pauli1 → ℝ)
    (ρ : Fin n → Pauli1) {T : Trellis.{u, 0} n (fun _ ↦ Pauli1)}
    (hMin : T.IsMinimalJoint (stabilizerJointCode C)) :
    ∃ e : Fin (2 ^ (2 * k)) ≃ T.V (Fin.last n), ∀ i : Fin (2 ^ (2 * k)),
      ∀ [DecidablePred (· ∈ cosetMul ρ (stabilizerJointCode C i))],
      sumProdDP T (fun t a ↦ p (ρ t * a)) n le_rfl (e i) =
        ∑ u ∈ Finset.univ.filter (· ∈ cosetMul ρ (stabilizerJointCode C i)),
          channelProb p u := by
  have hm := jointCanonicalTrellis_stabilizer_isMinimal.{u} C
  obtain ⟨iso⟩ := hm.2.2.2.2.1 T hMin; obtain ⟨e, he⟩ := hMin.1.2
  exact ⟨e, fun i _ ↦
    dml_sumProdDP_correct C p ρ hMin.1.1 (iso.isBiproper_iff.mp hm.2.2.1).1 e he i⟩

end MergedCosetsAndDML

end Papers.arxiv_2410_07897
end
