module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophie Huczynska, Sophie Hume, "New results
   on non-disjoint and classical strong external difference families", arXiv:2403.16284v1,
   https://arxiv.org/abs/2403.16284v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DifferenceSet.MultisetExternal

/-!
# Section 1 and Section 2.1: External Difference Hierarchy, Basic Constructions, and Examples

This file formalizes Figure 1 (`fig:SEDFdiagram`) and Section 2.1 (`main.tex:90-270`) of
Huczynska and Hume (`arXiv:2403.16284`), working on the canonical `Finset` and `Multiset`
predicates in `PaperLib.Combinatorics.DifferenceSet.StrongExternal` and
`PaperLib.Combinatorics.DifferenceSet.MultisetExternal`.

## Contents

- **Figure 1 (`fig:SEDFdiagram`)**: All twelve inclusion arrows among the classical external
  difference structures (PSEDF, SEDF, SCEDF, GPSEDF, GSEDF, EDF, GEDF, MGPSEDF, MGSEDF) and all
  seven inclusion arrows among the non-disjoint structures (PSEDF, SEDF, GPSEDF, GSEDF, MGPSEDF,
  MGSEDF).
- **Section 2.1 basic results & examples**:
  - Classical `(10, 2, 3, 1)`-SEDF in `ZMod 10` (`example_zmod10_classical_sedf`,
    `main.tex:107-109`).
  - Non-disjoint PSEDF/SEDF equivalences (`main.tex:138-144`) and `ZMod 9` witness (`L147-149`).
  - Proposition `GSEDF:basic` (`main.tex:170-178`): two-set classical GSEDF in `ZMod (k₁ * k₂ + 1)`
    and two-set non-disjoint GPSEDF/GSEDF in `ZMod (k₁ * k₂)`.
  - Non-disjoint GPSEDF/GSEDF hierarchy (`main.tex:181-190`), `ZMod 12` and `ZMod 30` GPSEDF/GSEDF
    examples (`L192-198`), `ZMod 12` MGPSEDF example (`L216-224`), `ZMod 13` classical MGPSEDF
    example (`L236-239`), SCEDF 2-SEDF characterization (`thm_scedf_iff_two_set_sedf`, `L249-252`),
    abelian classical PSEDF nonexistence (`thm_abelian_classical_psedf_nonexistence`, `L255-257`),
    and complement-union two-block reductions (`thm_gsedf_complement_union`, `L261-267`).
-/

namespace Papers.arxiv_2403_16284

open Finset

section PrivateHelpers

private lemma finTwo_eq (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma finThree_eq (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private lemma biUnion_val_eq_sum {α β : Type*} [DecidableEq β]
    (s : Finset α) (F : α → Finset β)
    (hdisj : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (F a) (F b)) :
    (s.biUnion F).val = ∑ j ∈ s, (F j).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hdisj_s : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Disjoint (F x) (F y) := fun x hx y hy hxy ↦
      hdisj x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy
    have hadisj : Disjoint (F a) (s.biUnion F) :=
      (Finset.disjoint_biUnion_right (F a) s F).mpr fun b hb ↦
        hdisj a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
          fun heq ↦ ha (heq ▸ hb)
    rw [Finset.biUnion_insert, Finset.sum_insert ha, ← ih hdisj_s,
      ← Finset.disjUnion_eq_union (F a) (s.biUnion F) hadisj, Finset.disjUnion_val]

private lemma sum_filter_count_sub_periodic {p c : ℕ} [NeZero (p * c)] (hp : 0 < p)
    (w : ZMod (p * c) → ℕ) (hw : ∀ x : ZMod (p * c), w (x + (p : ZMod (p * c))) = w x)
    (t δ : ZMod (p * c)) :
    (∑ r ∈ Finset.range p, w (((r : ℕ) : ZMod (p * c)) + t - δ)) =
      ∑ r ∈ Finset.range p, w ((r : ℕ) : ZMod (p * c)) := by
  have : NeZero p := ⟨hp.ne'⟩
  have hmod : ∀ x : ZMod (p * c), w x = w (((x.val % p : ℕ) : ZMod (p * c))) := by
    intro x
    have hmul : w (((x.val % p : ℕ) : ZMod (p * c)) +
        ((x.val / p : ℕ) : ZMod (p * c)) * (p : ZMod (p * c))) =
        w (((x.val % p : ℕ) : ZMod (p * c))) := by
      generalize x.val / p = q
      induction q with
      | zero => simp
      | succ q ih =>
        have hstep : (((x.val % p : ℕ) : ZMod (p * c)) +
            ((q + 1 : ℕ) : ZMod (p * c)) * (p : ZMod (p * c))) =
            (((x.val % p : ℕ) : ZMod (p * c)) +
              ((q : ℕ) : ZMod (p * c)) * (p : ZMod (p * c))) + (p : ZMod (p * c)) := by
          push_cast; ring
        rw [hstep, hw, ih]
    have hx : x = ((x.val % p : ℕ) : ZMod (p * c)) +
        ((x.val / p : ℕ) : ZMod (p * c)) * (p : ZMod (p * c)) := by
      have hdiv : x.val % p + x.val / p * p = x.val := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
      calc x = ((x.val : ℕ) : ZMod (p * c)) := (ZMod.natCast_zmod_val x).symm
        _ = ((x.val % p + x.val / p * p : ℕ) : ZMod (p * c)) := by rw [hdiv]
        _ = _ := by push_cast; ring
    conv_lhs => rw [hx]
    exact hmul
  let π : Fin p → Fin p := fun r ↦
    ⟨(((r.1 : ℕ) : ZMod (p * c)) + t - δ).val % p, Nat.mod_lt _ hp⟩
  have hπ_inj : Function.Injective π := by
    intro r₁ r₂ heq
    have hval : (((r₁.1 : ℕ) : ZMod (p * c)) + t - δ).val % p =
        (((r₂.1 : ℕ) : ZMod (p * c)) + t - δ).val % p := congrArg Fin.val heq
    have hcast : ∀ y : ZMod (p * c), ((y.val % p : ℕ) : ZMod p) =
        ZMod.castHom (dvd_mul_right p c) (ZMod p) y := by
      intro y
      have hy : ZMod.castHom (dvd_mul_right p c) (ZMod p) y = ((y.val : ℕ) : ZMod p) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val y]
        rw [map_natCast]
      rw [hy, ← ZMod.val_natCast p y.val, ZMod.natCast_zmod_val]
    have hz := congrArg (Nat.cast : ℕ → ZMod p) hval
    rw [hcast, hcast] at hz
    simp only [map_sub, map_add, map_natCast] at hz
    have hr : ((r₁.1 : ℕ) : ZMod p) = ((r₂.1 : ℕ) : ZMod p) := by linear_combination hz
    have hv := congrArg ZMod.val hr
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt r₁.2, Nat.mod_eq_of_lt r₂.2] at hv
    exact Fin.ext hv
  have hπ_bij : Function.Bijective π :=
    (Fintype.bijective_iff_injective_and_card π).mpr ⟨hπ_inj, rfl⟩
  calc (∑ r ∈ Finset.range p, w (((r : ℕ) : ZMod (p * c)) + t - δ))
      = ∑ r : Fin p, w (((r.1 : ℕ) : ZMod (p * c)) + t - δ) :=
        (Fin.sum_univ_eq_sum_range (fun r ↦ w (((r : ℕ) : ZMod (p * c)) + t - δ)) p).symm
    _ = ∑ r : Fin p, w (((π r).1 : ℕ) : ZMod (p * c)) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        exact hmod _
    _ = ∑ r : Fin p, w ((r.1 : ℕ) : ZMod (p * c)) :=
        Equiv.sum_comp (Equiv.ofBijective π hπ_bij) fun r ↦ w ((r.1 : ℕ) : ZMod (p * c))
    _ = ∑ r ∈ Finset.range p, w ((r : ℕ) : ZMod (p * c)) :=
        Fin.sum_univ_eq_sum_range (fun r ↦ w ((r : ℕ) : ZMod (p * c))) p

private lemma addDiffCount_block_periodic {p c : ℕ} [NeZero (p * c)] (hp : 0 < p)
    (T : Finset (ZMod (p * c))) (M : Multiset (ZMod (p * c)))
    (hM : ∀ x : ZMod (p * c), M.count (x + (p : ZMod (p * c))) = M.count x)
    (t₀ : ZMod (p * c))
    (hT : T = (Finset.range p).image fun r : ℕ ↦ ((r : ℕ) : ZMod (p * c)) + t₀)
    (hpc : p ≤ p * c) (g : ZMod (p * c)) :
    Multiset.addDiffCount T.val M g =
      ∑ r ∈ Finset.range p, M.count ((r : ℕ) : ZMod (p * c)) := by
  have hsum : Multiset.addDiffCount T.val M g = ∑ a ∈ T, M.count (a - g) := by
    have hMsum : M = ∑ x : ZMod (p * c), M.count x • ({x} : Multiset (ZMod (p * c))) := by
      refine Multiset.ext.mpr fun z ↦ ?_
      rw [Multiset.count_sum', Finset.sum_eq_single z]
      · simp
      · intro x _ hxz; simp [Ne.symm hxz]
      · intro hnz; exact absurd (Finset.mem_univ z) hnz
    have hTsum : T.val = ∑ a ∈ T, ({a} : Multiset (ZMod (p * c))) := by
      refine Multiset.ext.mpr fun z ↦ ?_
      rw [Multiset.count_sum']
      by_cases hz : z ∈ T
      · rw [Multiset.count_eq_one_of_mem T.nodup hz, Finset.sum_eq_single z]
        · simp
        · intro a _ haz; simp [haz.symm]
        · intro hnz; exact absurd hz hnz
      · rw [Multiset.count_eq_zero.mpr hz]
        exact (Finset.sum_eq_zero fun a ha ↦ by
          have haz : z ≠ a := fun h ↦ hz (h ▸ ha)
          simp [haz]).symm
    conv_lhs => rw [hTsum, hMsum]
    rw [Multiset.addDiffCount_sum_left]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Multiset.addDiffCount_sum_right]
    simp_rw [Multiset.addDiffCount_nsmul_right, Multiset.addDiffCount_singleton]
    have h1 : ∑ x : ZMod (p * c), M.count x * (if a + -x = g then 1 else 0) =
        ∑ x : ZMod (p * c), if x = a - g then M.count x else 0 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x = a - g
      · subst hx; simp [sub_eq_add_neg]
      · have hne : a + -x ≠ g := fun h ↦ hx (by linear_combination -h)
        simp [hx, hne]
    rw [h1, Finset.sum_ite_eq']
    simp
  rw [hsum, hT, Finset.sum_image]
  · exact sum_filter_count_sub_periodic hp (fun x ↦ M.count x) hM t₀ g
  · intro r₁ hr₁ r₂ hr₂ heq
    have h1 : r₁ < p * c := lt_of_lt_of_le (Finset.mem_range.mp hr₁) hpc
    have h2 : r₂ < p * c := lt_of_lt_of_le (Finset.mem_range.mp hr₂) hpc
    have hcast : ((r₁ : ℕ) : ZMod (p * c)) = ((r₂ : ℕ) : ZMod (p * c)) := by
      linear_combination heq
    have hv := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv

end PrivateHelpers

public section

/-! ### Figure 1 (`fig:SEDFdiagram`, `main.tex:54-84`) -/

section FigureOne

variable {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] {ι : Type*} [Fintype ι]

/-- Classical PSEDF implies classical SEDF (`fig:SEDFdiagram`, `main.tex:57-67`). -/
theorem fig1_classical_psedf_to_sedf [DecidableEq ι] {v m k lam : ℕ} {F : ι → Finset G}
    (hF : IsPairwiseStrongEDF v m k lam F) :
    IsStrongEDF v m k ((m - 1) * lam) F :=
  hF.isStrongEDF

/-- Classical PSEDF indexed by `Fin m` (`2 ≤ m`) implies classical SCEDF
(`fig:SEDFdiagram`, `main.tex:57-67`). -/
theorem fig1_classical_psedf_to_scedf {v m k lam : ℕ} {F : Fin m → Finset G}
    (hm2 : 2 ≤ m) (hF : IsPairwiseStrongEDF v m k lam F) :
    IsStrongCircularEDF v m k lam F :=
  hF.isStrongCircularEDF hm2

/-- Classical PSEDF implies classical GPSEDF (`fig:SEDFdiagram`, `main.tex:57-68`). -/
theorem fig1_classical_psedf_to_gpsedf {v m k lam : ℕ} {F : ι → Finset G}
    (hF : IsPairwiseStrongEDF v m k lam F) :
    IsGeneralizedPairwiseStrongEDF v m (fun _ ↦ k) F :=
  hF.isGeneralizedPairwiseStrongEDF

/-- Classical SEDF implies classical EDF (`fig:SEDFdiagram`, `main.tex:58-69`). -/
theorem fig1_classical_sedf_to_edf [DecidableEq ι] {v m k lam : ℕ} {F : ι → Finset G}
    (hF : IsStrongEDF v m k lam F) :
    IsExternalDifferenceFamily v m k (m * lam) F :=
  hF.isExternalDifferenceFamily

/-- Classical SEDF implies classical GSEDF (`fig:SEDFdiagram`, `main.tex:58-72`). -/
theorem fig1_classical_sedf_to_gsedf [DecidableEq ι] {v m k lam : ℕ} {F : ι → Finset G}
    (hF : IsStrongEDF v m k lam F) :
    IsGeneralizedStrongEDF v m (fun _ ↦ k) (fun _ ↦ lam) F :=
  hF.isGeneralizedStrongEDF

/-- Classical SEDF implies classical MGSEDF (`fig:SEDFdiagram`, `main.tex:58-67`). -/
theorem fig1_classical_sedf_to_mgsedf [DecidableEq ι] {v m k lam : ℕ} {F : ι → Finset G}
    (hF : IsStrongEDF v m k lam F) :
    Multiset.IsClassicalMGSEDF v m (fun _ ↦ k) (fun _ ↦ lam) (fun i ↦ (F i).val) :=
  hF.isGeneralizedStrongEDF.isClassicalMGSEDF

/-- Classical GPSEDF implies classical GSEDF (`fig:SEDFdiagram`, `main.tex:60-72`). -/
theorem fig1_classical_gpsedf_to_gsedf [DecidableEq ι] {v m : ℕ} {k : ι → ℕ} {F : ι → Finset G}
    (hF : IsGeneralizedPairwiseStrongEDF v m k F) :
    IsGeneralizedStrongEDF v m k
      (fun i ↦ if 1 < v then ∑ j ∈ (univ : Finset ι).erase i, (k i * k j) / (v - 1) else 0) F :=
  hF.isGeneralizedStrongEDF

/-- Classical GPSEDF implies classical MGPSEDF (`fig:SEDFdiagram`, `main.tex:60-68`). -/
theorem fig1_classical_gpsedf_to_mgpsedf {v m : ℕ} {k : ι → ℕ} {F : ι → Finset G}
    (hF : IsGeneralizedPairwiseStrongEDF v m k F) :
    Multiset.IsClassicalMGPSEDF v m k (fun i ↦ (F i).val) :=
  hF.isClassicalMGPSEDF

/-- Classical EDF implies classical GEDF (`fig:SEDFdiagram`, `main.tex:64-69`). -/
theorem fig1_classical_edf_to_gedf [DecidableEq ι] {v m k lam : ℕ} {F : ι → Finset G}
    (hF : IsExternalDifferenceFamily v m k lam F) :
    IsGeneralizedEDF v m (fun _ ↦ k) lam F :=
  hF.isGeneralizedEDF

/-- Classical GSEDF implies classical GEDF (`fig:SEDFdiagram`, `main.tex:62-71`). -/
theorem fig1_classical_gsedf_to_gedf [DecidableEq ι] {v m : ℕ} {k lam : ι → ℕ}
    {F : ι → Finset G} (hF : IsGeneralizedStrongEDF v m k lam F) :
    IsGeneralizedEDF v m k (∑ i : ι, lam i) F :=
  hF.isGeneralizedEDF

/-- Classical GSEDF implies classical MGSEDF (`fig:SEDFdiagram`, `main.tex:62-70`). -/
theorem fig1_classical_gsedf_to_mgsedf [DecidableEq ι] {v m : ℕ} {k lam : ι → ℕ}
    {F : ι → Finset G} (hF : IsGeneralizedStrongEDF v m k lam F) :
    Multiset.IsClassicalMGSEDF v m k lam (fun i ↦ (F i).val) :=
  hF.isClassicalMGSEDF

/-- Classical MGPSEDF implies classical MGSEDF (`fig:SEDFdiagram`, `main.tex:63-68`). -/
theorem fig1_classical_mgpsedf_to_mgsedf [DecidableEq ι] {v m : ℕ} {k : ι → ℕ}
    {F : ι → Multiset G} (hF : Multiset.IsClassicalMGPSEDF v m k F) :
    Multiset.IsClassicalMGSEDF v m k
      (fun i ↦ if 1 < v then ∑ j ∈ (univ : Finset ι).erase i, (k i * k j) / (v - 1) else 0) F :=
  hF.isClassicalMGSEDF

/-- Non-disjoint PSEDF implies non-disjoint SEDF (`fig:SEDFdiagram`, `main.tex:74-80`). -/
theorem fig1_nondisjoint_psedf_to_sedf [DecidableEq ι] {v m k lam : ℕ} {F : ι → Finset G}
    (hF : IsNonDisjointPSEDF v m k lam F) :
    IsNonDisjointSEDF v m k ((m - 1) * lam) F :=
  hF.isNonDisjointSEDF

/-- Non-disjoint PSEDF implies non-disjoint GPSEDF (`fig:SEDFdiagram`, `main.tex:74-81`). -/
theorem fig1_nondisjoint_psedf_to_gpsedf {v m k lam : ℕ} {F : ι → Finset G}
    (hF : IsNonDisjointPSEDF v m k lam F) :
    IsNonDisjointGPSEDF v m (fun _ ↦ k) F :=
  hF.isNonDisjointGPSEDF

/-- Non-disjoint SEDF implies non-disjoint GSEDF (`fig:SEDFdiagram`, `main.tex:75-80`). -/
theorem fig1_nondisjoint_sedf_to_gsedf [DecidableEq ι] {v m k lam : ℕ} {F : ι → Finset G}
    (hF : IsNonDisjointSEDF v m k lam F) :
    IsNonDisjointGSEDF v m (fun _ ↦ k) (fun _ ↦ lam) F :=
  hF.isNonDisjointGSEDF

/-- Non-disjoint GPSEDF implies non-disjoint GSEDF (`fig:SEDFdiagram`, `main.tex:76-82`). -/
theorem fig1_nondisjoint_gpsedf_to_gsedf [DecidableEq ι] {v m : ℕ} {k : ι → ℕ}
    {F : ι → Finset G} (hF : IsNonDisjointGPSEDF v m k F) :
    IsNonDisjointGSEDF v m k (fun i ↦ ∑ j ∈ (univ : Finset ι).erase i, (k i * k j) / v) F :=
  hF.isNonDisjointGSEDF

/-- Non-disjoint GPSEDF implies non-disjoint MGPSEDF (`fig:SEDFdiagram`, `main.tex:76-81`). -/
theorem fig1_nondisjoint_gpsedf_to_mgpsedf {v m : ℕ} {k : ι → ℕ} {F : ι → Finset G}
    (hF : IsNonDisjointGPSEDF v m k F) :
    Multiset.IsNonDisjointMGPSEDF v m k (fun i ↦ (F i).val) :=
  hF.isNonDisjointMGPSEDF

/-- Non-disjoint GSEDF implies non-disjoint MGSEDF (`fig:SEDFdiagram`, `main.tex:77-80`). -/
theorem fig1_nondisjoint_gsedf_to_mgsedf [DecidableEq ι] {v m : ℕ} {k lam : ι → ℕ}
    {F : ι → Finset G} (hF : IsNonDisjointGSEDF v m k lam F) :
    Multiset.IsNonDisjointMGSEDF v m k lam (fun i ↦ (F i).val) :=
  hF.isNonDisjointMGSEDF

/-- Non-disjoint MGPSEDF implies non-disjoint MGSEDF (`fig:SEDFdiagram`, `main.tex:78-81`). -/
theorem fig1_nondisjoint_mgpsedf_to_mgsedf [DecidableEq ι] {v m : ℕ} {k : ι → ℕ}
    {F : ι → Multiset G} (hF : Multiset.IsNonDisjointMGPSEDF v m k F) :
    Multiset.IsNonDisjointMGSEDF v m k
      (fun i ↦ ∑ j ∈ (univ : Finset ι).erase i, (k i * k j) / v) F :=
  hF.isNonDisjointMGSEDF

end FigureOne

/-! ### Section 2.1: Examples, Basic Propositions, and Structural Equivalences -/

/-- Example (`main.tex:107-109`): `{{0, 1, 2}, {3, 6, 9}}` is a classical `(10, 2, 3, 1)`-SEDF in
`ZMod 10`. -/
theorem example_zmod10_classical_sedf :
    IsStrongEDF 10 2 3 1 (![({0, 1, 2} : Finset (ZMod 10)), ({3, 6, 9} : Finset (ZMod 10))]) :=
  Finset.isStrongEDF_zmod_ten_witness

/-- Proposition (`main.tex:138-144`): basic relations between non-disjoint PSEDFs and SEDFs. -/
theorem prop_nondisjoint_psedf_basic {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (∀ {v m k lam : ℕ} {F : ι → Finset G},
      IsNonDisjointPSEDF v m k lam F → IsNonDisjointSEDF v m k ((m - 1) * lam) F) ∧
    (∀ {v k lam : ℕ} {F : ι → Finset G},
      IsNonDisjointSEDF v 2 k lam F → IsNonDisjointPSEDF v 2 k lam F) ∧
    (∀ {v m k lam : ℕ} {F : ι → Finset G},
      Fintype.card G = v → Fintype.card ι = m → 2 ≤ m →
        (IsNonDisjointPSEDF v m k lam F ↔
          ∀ ⦃i j : ι⦄, i ≠ j → IsNonDisjointPSEDF v 2 k lam ![F i, F j])) :=
  ⟨fun h ↦ h.isNonDisjointSEDF, fun h ↦ h.isNonDisjointPSEDF_of_card_two,
    fun hv hm hm2 ↦ isNonDisjointPSEDF_iff_pair hv hm hm2⟩

/-- Example (`main.tex:147-149`): `{{0, 1, 2}, {0, 3, 6}}` is a non-disjoint `(9, 2, 3, 1)`-PSEDF
and a non-disjoint `(9, 2, 3, 1)`-SEDF in `ZMod 9`. -/
theorem example_zmod9_nondisjoint_psedf :
    IsNonDisjointPSEDF 9 2 3 1
        (![({0, 1, 2} : Finset (ZMod 9)), ({0, 3, 6} : Finset (ZMod 9))]) ∧
      IsNonDisjointSEDF 9 2 3 1
        (![({0, 1, 2} : Finset (ZMod 9)), ({0, 3, 6} : Finset (ZMod 9))]) :=
  ⟨Finset.isNonDisjointPSEDF_zmod_nine_witness,
    by simpa using Finset.isNonDisjointPSEDF_zmod_nine_witness.isNonDisjointSEDF⟩

/-- Proposition (`\label{GSEDF:basic}`, `main.tex:170-178`, part (i)): for `1 ≤ k₁`, `1 ≤ k₂`, the
sets `{0, ..., k₁ - 1}` and `{k₁, 2k₁, ..., k₁ k₂}` form a classical
`(k₁ k₂ + 1, 2; k₁, k₂; 1, 1)`-GSEDF in `ZMod (k₁ * k₂ + 1)`. -/
theorem prop_classical_two_set_gds {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    let v := k₁ * k₂ + 1
    let A₁ : Finset (ZMod v) := (Finset.range k₁).image (Nat.cast : ℕ → ZMod v)
    let A₂ : Finset (ZMod v) := (Finset.Icc 1 k₂).image fun j ↦ ((j * k₁ : ℕ) : ZMod v)
    IsGeneralizedStrongEDF v 2 ![k₁, k₂] ![1, 1] ![A₁, A₂] := by
  intro v A₁ A₂
  have hcast_inj : ∀ {x y : ℕ}, x < v → y < v →
      ((x : ℕ) : ZMod v) = ((y : ℕ) : ZMod v) → x = y := by
    intro x y hx hy heq
    have hz := congrArg ZMod.val heq
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hz
  have hk₁_lt : k₁ ≤ k₁ * k₂ := Nat.le_mul_of_pos_right k₁ hk₂
  have hA₁_card : #A₁ = k₁ := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range k₁
    · intro x hx y hy heq
      rw [Finset.coe_range, Set.mem_Iio] at hx hy
      exact hcast_inj (by omega) (by omega) heq
  have hA₂_card : #A₂ = k₂ := by
    rw [Finset.card_image_of_injOn]
    · exact Nat.card_Icc 1 k₂ |>.trans (by omega)
    · intro x hx y hy heq
      rw [Finset.coe_Icc, Set.mem_Icc] at hx hy
      have hxlt : x * k₁ < v :=
        Nat.lt_succ_of_le ((Nat.mul_le_mul_right k₁ hx.2).trans_eq (Nat.mul_comm _ _))
      have hylt : y * k₁ < v :=
        Nat.lt_succ_of_le ((Nat.mul_le_mul_right k₁ hy.2).trans_eq (Nat.mul_comm _ _))
      exact Nat.eq_of_mul_eq_mul_right hk₁ (hcast_inj hxlt hylt heq)
  have hdisj : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]
    rintro z hz₁ hz₂
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz₁
    obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hz₂
    rw [Finset.mem_range] at ha
    rw [Finset.mem_Icc] at hj
    have hjlt : j * k₁ < v :=
      Nat.lt_succ_of_le ((Nat.mul_le_mul_right k₁ hj.2).trans_eq (Nat.mul_comm _ _))
    have heq : j * k₁ = a := hcast_inj hjlt (by omega) hjeq
    have hle : k₁ ≤ j * k₁ := Nat.le_mul_of_pos_left k₁ hj.1
    omega
  have hdiff12 : ∀ g : ZMod v, g ≠ 0 → Finset.addDiffCount A₁ A₂ g = 1 := by
    intro g hg
    have hgpos : 1 ≤ g.val := Nat.pos_of_ne_zero fun h0 ↦ hg (by
      rw [← ZMod.natCast_zmod_val g, h0, Nat.cast_zero])
    have hglt : g.val < v := ZMod.val_lt g
    let t := v - g.val
    have ht_pos : 1 ≤ t := by omega
    have ht_le : t ≤ k₁ * k₂ := by omega
    let q := (t - 1) / k₁
    let r := (t - 1) % k₁
    have hq_lt : q < k₂ := by
      have hlt : t - 1 < k₂ * k₁ := by rw [Nat.mul_comm]; omega
      exact (Nat.div_lt_iff_lt_mul hk₁).mpr hlt
    have hr_lt : r < k₁ := Nat.mod_lt _ hk₁
    let a₀ := k₁ - 1 - r
    let j₀ := q + 1
    have ha₀_mem : a₀ ∈ Finset.range k₁ := Finset.mem_range.mpr (by omega)
    have hj₀_mem : j₀ ∈ Finset.Icc 1 k₂ := Finset.mem_Icc.mpr ⟨Nat.succ_pos _, hq_lt⟩
    have ht_eq : j₀ * k₁ - a₀ = t := by
      have hdm : k₁ * q + r = t - 1 := Nat.div_add_mod (t - 1) k₁
      have hjmul : j₀ * k₁ = k₁ * q + k₁ := by dsimp [j₀]; ring
      rw [hjmul]
      dsimp [a₀]
      omega
    have heq0 : ((a₀ : ℕ) : ZMod v) - ((j₀ * k₁ : ℕ) : ZMod v) = g := by
      have hg' : (g.val : ZMod v) = g := ZMod.natCast_zmod_val g
      have hv0 : (v : ZMod v) = 0 := ZMod.natCast_self v
      have hja : j₀ * k₁ = a₀ + t := by omega
      have hgv : ((t : ℕ) : ZMod v) + ((g.val : ℕ) : ZMod v) = ((v : ℕ) : ZMod v) := by
        have hnat : t + g.val = v := by omega
        have := congrArg (Nat.cast : ℕ → ZMod v) hnat
        push_cast at this
        exact this
      rw [← hg', hja]
      push_cast
      rw [hv0] at hgv
      linear_combination -hgv
    rw [Finset.addDiffCount_eq_card_filter_sub, Finset.card_eq_one]
    refine ⟨(((a₀ : ℕ) : ZMod v), ((j₀ * k₁ : ℕ) : ZMod v)), ?_⟩
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Prod.ext_iff]
    constructor
    · rintro ⟨⟨hx, hy⟩, hxy⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      rw [Finset.mem_range] at ha
      rw [Finset.mem_Icc] at hj
      have hle1 : a ≤ j * k₁ := le_trans (le_of_lt ha) (Nat.le_mul_of_pos_left k₁ hj.1)
      have hle2 : a₀ ≤ j₀ * k₁ := by omega
      have hrel : (((j * k₁ - a : ℕ) : ZMod v)) = (((t : ℕ) : ZMod v)) := by
        have hdiff_eq : ((a : ℕ) : ZMod v) - ((j * k₁ : ℕ) : ZMod v) =
            ((a₀ : ℕ) : ZMod v) - ((j₀ * k₁ : ℕ) : ZMod v) := hxy.trans heq0.symm
        calc ((j * k₁ - a : ℕ) : ZMod v)
            = ((j * k₁ : ℕ) : ZMod v) - ((a : ℕ) : ZMod v) := by rw [Nat.cast_sub hle1]
          _ = ((j₀ * k₁ : ℕ) : ZMod v) - ((a₀ : ℕ) : ZMod v) := by linear_combination -hdiff_eq
          _ = ((t : ℕ) : ZMod v) := by rw [← Nat.cast_sub hle2, ht_eq]
      have hjk_le : j * k₁ ≤ k₁ * k₂ :=
        (Nat.mul_le_mul_right k₁ hj.2).trans_eq (Nat.mul_comm _ _)
      have hjalt : j * k₁ - a < v := by omega
      have heq_nat : j * k₁ - a = t := hcast_inj hjalt (by omega) hrel
      have huniq : j * k₁ + a₀ = j₀ * k₁ + a := by omega
      have ha_eq : a = a₀ := by
        have hm1 : (j * k₁ + a₀) % k₁ = a₀ := by
          rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
        have hm2 : (j₀ * k₁ + a) % k₁ = a := by
          rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt ha]
        rw [huniq, hm2] at hm1
        exact hm1
      have hj_eq : j = j₀ := by
        have hm : j * k₁ = j₀ * k₁ := by omega
        exact Nat.eq_of_mul_eq_mul_right hk₁ hm
      subst ha_eq; subst hj_eq
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨Finset.mem_image_of_mem _ ha₀_mem, Finset.mem_image_of_mem _ hj₀_mem⟩, heq0⟩
  rw [Finset.isGeneralizedStrongEDF_iff, ZMod.card, Fintype.card_fin]
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · intro i
    rcases finTwo_eq i with rfl | rfl <;> [exact hA₁_card; exact hA₂_card]
  · intro i j hij
    rcases finTwo_eq i with rfl | rfl <;> rcases finTwo_eq j with rfl | rfl
    · exact absurd rfl hij
    · exact hdisj
    · exact hdisj.symm
    · exact absurd rfl hij
  · intro i g hg
    have h0 : ((Finset.univ : Finset (Fin 2)).erase 0) = {1} := by decide
    have h1 : ((Finset.univ : Finset (Fin 2)).erase 1) = {0} := by decide
    rcases finTwo_eq i with rfl | rfl
    · rw [h0, Finset.sum_singleton]
      exact hdiff12 g hg
    · rw [h1, Finset.sum_singleton]
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← neg_neg g, Finset.addDiffCount_neg_comm]
      exact hdiff12 (-g) (neg_ne_zero.mpr hg)

/-- Proposition (`\label{GSEDF:basic}`, `main.tex:170-178`, part (ii)): for `1 ≤ k₁`, `1 ≤ k₂`, the
sets `{0, ..., k₁ - 1}` and `{0, k₁, ..., k₁(k₂ - 1)}` form a non-disjoint
`(k₁ k₂, 2; k₁, k₂)`-GPSEDF and `(k₁ k₂, 2; k₁, k₂; 1, 1)`-GSEDF in `ZMod (k₁ * k₂)`. -/
theorem prop_nondisjoint_two_set_gpsedf {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    let v := k₁ * k₂
    let _ : NeZero v := ⟨(Nat.mul_pos hk₁ hk₂).ne'⟩
    let B₁ : Finset (ZMod v) := (Finset.range k₁).image (Nat.cast : ℕ → ZMod v)
    let B₂ : Finset (ZMod v) := (Finset.range k₂).image fun j ↦ ((j * k₁ : ℕ) : ZMod v)
    IsNonDisjointGPSEDF v 2 ![k₁, k₂] ![B₁, B₂] ∧
      IsNonDisjointGSEDF v 2 ![k₁, k₂] ![1, 1] ![B₁, B₂] := by
  intro v _ B₁ B₂
  have hvpos : 0 < v := Nat.mul_pos hk₁ hk₂
  have hcast_inj : ∀ {x y : ℕ}, x < v → y < v →
      ((x : ℕ) : ZMod v) = ((y : ℕ) : ZMod v) → x = y := by
    intro x y hx hy heq
    have hz := congrArg ZMod.val heq
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hz
  have hB₁_card : #B₁ = k₁ := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range k₁
    · intro x hx y hy heq
      rw [Finset.coe_range, Set.mem_Iio] at hx hy
      exact hcast_inj (Nat.lt_of_lt_of_le hx (Nat.le_mul_of_pos_right k₁ hk₂))
        (Nat.lt_of_lt_of_le hy (Nat.le_mul_of_pos_right k₁ hk₂)) heq
  have hB₂_card : #B₂ = k₂ := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range k₂
    · intro x hx y hy heq
      rw [Finset.coe_range, Set.mem_Iio] at hx hy
      have hxlt : x * k₁ < v := (Nat.mul_lt_mul_of_pos_right hx hk₁).trans_eq (Nat.mul_comm _ _)
      have hylt : y * k₁ < v := (Nat.mul_lt_mul_of_pos_right hy hk₁).trans_eq (Nat.mul_comm _ _)
      exact Nat.eq_of_mul_eq_mul_right hk₁ (hcast_inj hxlt hylt heq)
  have hdiff12 : ∀ g : ZMod v, Finset.addDiffCount B₁ B₂ g = 1 := by
    intro g
    let φ : Fin k₁ × Fin k₂ → ZMod v :=
      fun p ↦ ((p.1.1 : ℕ) : ZMod v) - ((p.2.1 * k₁ : ℕ) : ZMod v)
    have hφ_inj : Function.Injective φ := by
      intro ⟨a₁, j₁⟩ ⟨a₂, j₂⟩ heq
      dsimp only [φ] at heq
      have hmod := congrArg (ZMod.castHom (dvd_mul_right k₁ k₂) (ZMod k₁)) heq
      rw [map_sub, map_sub, map_natCast, map_natCast, map_natCast, map_natCast] at hmod
      have : NeZero k₁ := ⟨by omega⟩
      simp only [Nat.cast_mul, ZMod.natCast_self, mul_zero, sub_zero] at hmod
      have ha_val := congrArg ZMod.val hmod
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt a₁.2,
        Nat.mod_eq_of_lt a₂.2] at ha_val
      have ha_eq : a₁ = a₂ := Fin.ext ha_val
      have hja : ((j₁.1 * k₁ : ℕ) : ZMod v) = ((j₂.1 * k₁ : ℕ) : ZMod v) := by
        subst ha_eq; linear_combination -heq
      have hj₁lt : j₁.1 * k₁ < v :=
        (Nat.mul_lt_mul_of_pos_right j₁.2 hk₁).trans_eq (Nat.mul_comm _ _)
      have hj₂lt : j₂.1 * k₁ < v :=
        (Nat.mul_lt_mul_of_pos_right j₂.2 hk₁).trans_eq (Nat.mul_comm _ _)
      exact Prod.ext ha_eq (Fin.ext (Nat.eq_of_mul_eq_mul_right hk₁ (hcast_inj hj₁lt hj₂lt hja)))
    have hφ_bij : Function.Bijective φ :=
      (Fintype.bijective_iff_injective_and_card φ).mpr
        ⟨hφ_inj, by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ZMod.card]⟩
    obtain ⟨⟨a₀, j₀⟩, hφ_eq⟩ := hφ_bij.2 g
    rw [Finset.addDiffCount_eq_card_filter_sub, Finset.card_eq_one]
    refine ⟨(((a₀.1 : ℕ) : ZMod v), ((j₀.1 * k₁ : ℕ) : ZMod v)), ?_⟩
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Prod.ext_iff]
    constructor
    · rintro ⟨⟨hx, hy⟩, hxy⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      rw [Finset.mem_range] at ha hj
      have hφ_same : φ (⟨a, ha⟩, ⟨j, hj⟩) = φ (a₀, j₀) := hxy.trans hφ_eq.symm
      obtain ⟨ha_eq, hj_eq⟩ := Prod.ext_iff.mp (hφ_inj hφ_same)
      have ha' := congrArg Fin.val ha_eq
      have hj' := congrArg Fin.val hj_eq
      dsimp only at ha' hj'
      subst ha'; subst hj'
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨Finset.mem_image_of_mem _ (Finset.mem_range.mpr a₀.2),
        Finset.mem_image_of_mem _ (Finset.mem_range.mpr j₀.2)⟩, hφ_eq⟩
  have hgp : IsNonDisjointGPSEDF v 2 ![k₁, k₂] ![B₁, B₂] := by
    refine IsNonDisjointGPSEDF.of_const (ZMod.card v) (Fintype.card_fin 2) ?_ ?_
    · intro i; rcases finTwo_eq i with rfl | rfl <;> [exact hB₁_card; exact hB₂_card]
    · intro i j hij
      rcases finTwo_eq i with rfl | rfl <;> rcases finTwo_eq j with rfl | rfl
      · exact absurd rfl hij
      · exact ⟨1, hdiff12⟩
      · exact ⟨1, fun g ↦ by
          dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [← neg_neg g, Finset.addDiffCount_neg_comm, hdiff12 (-g)]⟩
      · exact absurd rfl hij
  refine ⟨hgp, ?_⟩
  have hgs := hgp.isNonDisjointGSEDF
  have hlam : (fun i : Fin 2 ↦
      ∑ j ∈ (Finset.univ : Finset (Fin 2)).erase i, (![k₁, k₂] i * ![k₁, k₂] j) / v) =
      ![1, 1] := by
    ext i
    have h0 : ((Finset.univ : Finset (Fin 2)).erase 0) = {1} := by decide
    have h1 : ((Finset.univ : Finset (Fin 2)).erase 1) = {0} := by decide
    rcases finTwo_eq i with rfl | rfl
    · simp [h0, v, Nat.div_self hvpos]
    · simp [h1, v, Nat.mul_comm k₂ k₁, Nat.div_self hvpos]
  rwa [hlam] at hgs

/-- Proposition (`main.tex:181-190`): relations among non-disjoint SEDFs, PSEDFs, GSEDFs, and
GPSEDFs, including `gpsedfLambdaMatrix`. -/
theorem prop_gpsedf_hierarchy {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (∀ {v m k lam : ℕ} {F : ι → Finset G},
      IsNonDisjointSEDF v m k lam F → IsNonDisjointGSEDF v m (fun _ ↦ k) (fun _ ↦ lam) F) ∧
    (∀ {v m k lam : ℕ} {F : ι → Finset G},
      IsNonDisjointPSEDF v m k lam F →
        IsNonDisjointGPSEDF v m (fun _ ↦ k) F ∧
          (1 ≤ v → 2 ≤ m →
            Finset.gpsedfLambdaMatrix v (fun _ : ι ↦ k) =
              Matrix.of fun i j ↦ if i = j then 0 else (k * k) / v)) ∧
    (∀ {v : ℕ} {k lam : ι → ℕ} {F : ι → Finset G},
      IsNonDisjointGSEDF v 2 k lam F → IsNonDisjointGPSEDF v 2 k F ∧ ∀ i j : ι, lam i = lam j) ∧
    (∀ {v m : ℕ} {k : ι → ℕ} {F : ι → Finset G},
      IsNonDisjointGPSEDF v m k F →
        IsNonDisjointGSEDF v m k (fun i ↦ ∑ j ∈ (univ : Finset ι).erase i, (k i * k j) / v) F) ∧
    (∀ {v m : ℕ} {k : ι → ℕ} {F : ι → Finset G},
      Fintype.card G = v → Fintype.card ι = m → 2 ≤ m →
        (IsNonDisjointGPSEDF v m k F ↔
          ∀ ⦃i j : ι⦄, i ≠ j → IsNonDisjointGPSEDF v 2 ![k i, k j] ![F i, F j])) := by
  refine ⟨fun h ↦ h.isNonDisjointGSEDF, ?_, fun h ↦ h.isNonDisjointGPSEDF_of_card_two,
    fun h ↦ h.isNonDisjointGSEDF, fun hv hm hm2 ↦ isNonDisjointGPSEDF_iff_pair hv hm hm2⟩
  intro v m k lam F hF
  refine ⟨hF.isNonDisjointGPSEDF, fun _ _ ↦ ?_⟩
  ext i j
  simp [Finset.gpsedfLambdaMatrix_apply]

/-- Example (`main.tex:192-194`): in `ZMod 12`, `{0..5}`, `{0,1,2,6,7,8}`, and
`{0,1,3,4,6,7,9,10}` form a non-disjoint `(12, 3; 6, 6, 8)`-GPSEDF with `λ_{0,1}=3`, `λ_{1,2}=4`,
`λ_{0,2}=4`, and hence a non-disjoint `(12, 3; 6, 6, 8; 7, 7, 8)`-GSEDF. -/
theorem example_zmod12_nondisjoint_gpsedf :
    let F : Fin 3 → Finset (ZMod 12) :=
      ![{0, 1, 2, 3, 4, 5}, {0, 1, 2, 6, 7, 8}, {0, 1, 3, 4, 6, 7, 9, 10}]
    IsNonDisjointGPSEDF 12 3 ![6, 6, 8] F ∧
      Finset.gpsedfLambdaMatrix 12 ![6, 6, 8] =
        !![0, 3, 4; 3, 0, 4; 4, 4, 0] ∧
      IsNonDisjointGSEDF 12 3 ![6, 6, 8] ![7, 7, 8] F := by
  intro F
  have hgp : IsNonDisjointGPSEDF 12 3 ![6, 6, 8] F := Finset.isNonDisjointGPSEDF_zmod_twelve_witness
  have hmat : Finset.gpsedfLambdaMatrix 12 ![6, 6, 8] = !![0, 3, 4; 3, 0, 4; 4, 4, 0] := by
    ext i j
    simp only [Finset.gpsedfLambdaMatrix_apply]
    rcases finThree_eq i with rfl | rfl | rfl <;>
      rcases finThree_eq j with rfl | rfl | rfl <;> decide
  have hgs := hgp.isNonDisjointGSEDF
  have hlam : (fun i : Fin 3 ↦
      ∑ j ∈ (Finset.univ : Finset (Fin 3)).erase i, (![6, 6, 8] i * ![6, 6, 8] j) / 12) =
      ![7, 7, 8] := by
    ext i; rcases finThree_eq i with rfl | rfl | rfl <;> decide
  rw [hlam] at hgs
  exact ⟨hgp, hmat, hgs⟩

/-- Example (`main.tex:196-198`): in `ZMod 30`, the three explicit subsets form a non-disjoint
`(30, 3; 18, 15, 20)`-GPSEDF with `λ_{0,1}=9`, `λ_{1,2}=10`, `λ_{0,2}=12`, and a non-disjoint
`(30, 3; 18, 15, 20; 21, 19, 22)`-GSEDF. -/
theorem example_zmod30_nondisjoint_gpsedf :
    let F : Fin 3 → Finset (ZMod 30) :=
      ![{0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17},
        {0, 1, 2, 6, 7, 8, 12, 13, 14, 18, 19, 20, 24, 25, 26},
        {0, 1, 3, 4, 6, 7, 9, 10, 12, 13, 15, 16, 18, 19, 21, 22, 24, 25, 27, 28}]
    IsNonDisjointGPSEDF 30 3 ![18, 15, 20] F ∧
      Finset.gpsedfLambdaMatrix 30 ![18, 15, 20] =
        !![0, 9, 12; 9, 0, 10; 12, 10, 0] ∧
      IsNonDisjointGSEDF 30 3 ![18, 15, 20] ![21, 19, 22] F := by
  intro F
  have hper6 : ∀ x : ZMod 30, (F 1).val.count (x + (6 : ZMod 30)) = (F 1).val.count x := by
    decide
  have hper3 : ∀ x : ZMod 30, (F 2).val.count (x + (3 : ZMod 30)) = (F 2).val.count x := by
    decide
  let blk6 : ℕ → Finset (ZMod 30) := fun q ↦
    (Finset.range 6).image fun r : ℕ ↦ ((r : ℕ) : ZMod 30) + ((6 * q : ℕ) : ZMod 30)
  let blk3 : ℕ → Finset (ZMod 30) := fun q ↦
    (Finset.range 3).image fun r : ℕ ↦ ((r : ℕ) : ZMod 30) + ((3 * q : ℕ) : ZMod 30)
  let blk3s6 : ℕ → Finset (ZMod 30) := fun q ↦
    (Finset.range 3).image fun r : ℕ ↦ ((r : ℕ) : ZMod 30) + ((6 * q : ℕ) : ZMod 30)
  have hF0_6 : (F 0).val = ∑ q ∈ Finset.range 3, (blk6 q).val := by
    have heq : F 0 = (Finset.range 3).biUnion blk6 := by decide
    rw [heq]
    exact biUnion_val_eq_sum (Finset.range 3) blk6 (by decide)
  have hF0_3 : (F 0).val = ∑ q ∈ Finset.range 6, (blk3 q).val := by
    have heq : F 0 = (Finset.range 6).biUnion blk3 := by decide
    rw [heq]
    exact biUnion_val_eq_sum (Finset.range 6) blk3 (by decide)
  have hF1_3 : (F 1).val = ∑ q ∈ Finset.range 5, (blk3s6 q).val := by
    have heq : F 1 = (Finset.range 5).biUnion blk3s6 := by decide
    rw [heq]
    exact biUnion_val_eq_sum (Finset.range 5) blk3s6 (by decide)
  have hsum6 : ∑ r ∈ Finset.range 6, (F 1).val.count ((r : ℕ) : ZMod 30) = 3 := by decide
  have hsum3 : ∑ r ∈ Finset.range 3, (F 2).val.count ((r : ℕ) : ZMod 30) = 2 := by decide
  have h01 : ∀ g : ZMod 30, Finset.addDiffCount (F 0) (F 1) g = 9 := by
    intro g
    rw [Finset.addDiffCount_eq_multiset_addDiffCount, hF0_6, Multiset.addDiffCount_sum_left]
    have hterm : ∀ q ∈ Finset.range 3,
        Multiset.addDiffCount (blk6 q).val (F 1).val g = 3 := by
      intro q _
      rw [addDiffCount_block_periodic (p := 6) (c := 5) (by decide) (blk6 q) (F 1).val
        hper6 ((6 * q : ℕ) : ZMod 30) rfl (by decide) g, hsum6]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have h02 : ∀ g : ZMod 30, Finset.addDiffCount (F 0) (F 2) g = 12 := by
    intro g
    rw [Finset.addDiffCount_eq_multiset_addDiffCount, hF0_3, Multiset.addDiffCount_sum_left]
    have hterm : ∀ q ∈ Finset.range 6,
        Multiset.addDiffCount (blk3 q).val (F 2).val g = 2 := by
      intro q _
      rw [addDiffCount_block_periodic (p := 3) (c := 10) (by decide) (blk3 q) (F 2).val
        hper3 ((3 * q : ℕ) : ZMod 30) rfl (by decide) g, hsum3]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have h12 : ∀ g : ZMod 30, Finset.addDiffCount (F 1) (F 2) g = 10 := by
    intro g
    rw [Finset.addDiffCount_eq_multiset_addDiffCount, hF1_3, Multiset.addDiffCount_sum_left]
    have hterm : ∀ q ∈ Finset.range 5,
        Multiset.addDiffCount (blk3s6 q).val (F 2).val g = 2 := by
      intro q _
      rw [addDiffCount_block_periodic (p := 3) (c := 10) (by decide) (blk3s6 q) (F 2).val
        hper3 ((6 * q : ℕ) : ZMod 30) rfl (by decide) g, hsum3]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hgp : IsNonDisjointGPSEDF 30 3 ![18, 15, 20] F := by
    refine IsNonDisjointGPSEDF.of_const (ZMod.card 30) (Fintype.card_fin 3) ?_ ?_
    · intro i; rcases finThree_eq i with rfl | rfl | rfl <;> decide
    · intro i j hij
      rcases finThree_eq i with rfl | rfl | rfl <;>
        rcases finThree_eq j with rfl | rfl | rfl
      · exact absurd rfl hij
      · exact ⟨9, h01⟩
      · exact ⟨12, h02⟩
      · exact ⟨9, fun g ↦ by rw [← neg_neg g, Finset.addDiffCount_neg_comm, h01 (-g)]⟩
      · exact absurd rfl hij
      · exact ⟨10, h12⟩
      · exact ⟨12, fun g ↦ by rw [← neg_neg g, Finset.addDiffCount_neg_comm, h02 (-g)]⟩
      · exact ⟨10, fun g ↦ by rw [← neg_neg g, Finset.addDiffCount_neg_comm, h12 (-g)]⟩
      · exact absurd rfl hij
  have hmat : Finset.gpsedfLambdaMatrix 30 ![18, 15, 20] = !![0, 9, 12; 9, 0, 10; 12, 10, 0] := by
    ext i j
    simp only [Finset.gpsedfLambdaMatrix_apply]
    rcases finThree_eq i with rfl | rfl | rfl <;>
      rcases finThree_eq j with rfl | rfl | rfl <;> decide
  have hgs := hgp.isNonDisjointGSEDF
  have hlam : (fun i : Fin 3 ↦
      ∑ j ∈ (Finset.univ : Finset (Fin 3)).erase i, (![18, 15, 20] i * ![18, 15, 20] j) / 30) =
      ![21, 19, 22] := by
    ext i; rcases finThree_eq i with rfl | rfl | rfl <;> decide
  rw [hlam] at hgs
  exact ⟨hgp, hmat, hgs⟩

/-- Example (`main.tex:216-224`): the three multisets in `ZMod 12` form a non-disjoint
`(12, 3; 12, 30, 36)`-MGPSEDF with `λ_{0,1}=30`, `λ_{0,2}=36`, and `λ_{1,2}=90`. -/
theorem example_zmod12_nondisjoint_mgpsedf :
    let M₀ : Multiset (ZMod 12) :=
      ∑ a ∈ ({0, 1, 2, 3, 4, 5} : Finset (ZMod 12)), Multiset.replicate 2 a
    let M₁ : Multiset (ZMod 12) :=
      (∑ a ∈ ({0, 1, 2, 6, 7, 8} : Finset (ZMod 12)), Multiset.replicate 3 a) +
        (∑ a ∈ ({3, 4, 5, 9, 10, 11} : Finset (ZMod 12)), Multiset.replicate 2 a)
    let M₂ : Multiset (ZMod 12) :=
      (∑ a ∈ ({0, 3, 6, 9} : Finset (ZMod 12)), Multiset.replicate 4 a) +
        (∑ a ∈ ({1, 4, 7, 10} : Finset (ZMod 12)), Multiset.replicate 5 a)
    Multiset.IsNonDisjointMGPSEDF 12 3 ![12, 30, 36] ![M₀, M₁, M₂] ∧
      Multiset.mgpsedfLambdaMatrix 12 ![12, 30, 36] =
        !![0, 30, 36; 30, 0, 90; 36, 90, 0] := by
  intro M₀ M₁ M₂
  let B₀ : Finset (ZMod 12) := {0, 1, 2, 3, 4, 5}
  let B₃₀ : Finset (ZMod 12) := {0, 1, 2}
  let B₃₃ : Finset (ZMod 12) := {3, 4, 5}
  let B₃₆ : Finset (ZMod 12) := {6, 7, 8}
  have hM₀ : M₀ = 2 • B₀.val := by
    refine Multiset.ext.mpr fun x ↦ ?_
    fin_cases x <;> decide
  have hM₁ : M₁ = 2 • (Finset.univ : Finset (ZMod 12)).val + (B₃₀.val + B₃₆.val) := by
    refine Multiset.ext.mpr fun x ↦ ?_
    fin_cases x <;> decide
  have hper1 : ∀ x : ZMod 12, M₁.count (x + (6 : ZMod 12)) = M₁.count x := by
    intro x; fin_cases x <;> decide
  have hper2 : ∀ x : ZMod 12, M₂.count (x + (3 : ZMod 12)) = M₂.count x := by
    intro x; fin_cases x <;> decide
  have hB₀_6 : B₀ = (Finset.range 6).image fun r : ℕ ↦ ((r : ℕ) : ZMod 12) + 0 := by decide
  have hB₀_3 : B₀.val = B₃₀.val + B₃₃.val := by
    refine Multiset.ext.mpr fun x ↦ ?_; fin_cases x <;> decide
  have hB₃₀ : B₃₀ = (Finset.range 3).image fun r : ℕ ↦ ((r : ℕ) : ZMod 12) + 0 := by decide
  have hB₃₃ : B₃₃ = (Finset.range 3).image fun r : ℕ ↦ ((r : ℕ) : ZMod 12) + 3 := by decide
  have hB₃₆ : B₃₆ = (Finset.range 3).image fun r : ℕ ↦ ((r : ℕ) : ZMod 12) + 6 := by decide
  have hs6 : ∑ r ∈ Finset.range 6, M₁.count ((r : ℕ) : ZMod 12) = 15 := by decide
  have hs3 : ∑ r ∈ Finset.range 3, M₂.count ((r : ℕ) : ZMod 12) = 9 := by decide
  have h01 : ∀ g : ZMod 12, Multiset.addDiffCount M₀ M₁ g = 30 := by
    intro g
    rw [hM₀, Multiset.addDiffCount_nsmul_left]
    have hc : Multiset.addDiffCount B₀.val M₁ g = 15 := by
      rw [addDiffCount_block_periodic (p := 6) (c := 2) (by decide) B₀ M₁ hper1 0 hB₀_6
        (by decide) g, hs6]
    rw [hc]
  have h02 : ∀ g : ZMod 12, Multiset.addDiffCount M₀ M₂ g = 36 := by
    intro g
    rw [hM₀, Multiset.addDiffCount_nsmul_left, hB₀_3, Multiset.addDiffCount_add_left]
    have hc1 : Multiset.addDiffCount B₃₀.val M₂ g = 9 := by
      rw [addDiffCount_block_periodic (p := 3) (c := 4) (by decide) B₃₀ M₂ hper2 0 hB₃₀
        (by decide) g, hs3]
    have hc2 : Multiset.addDiffCount B₃₃.val M₂ g = 9 := by
      rw [addDiffCount_block_periodic (p := 3) (c := 4) (by decide) B₃₃ M₂ hper2 3 hB₃₃
        (by decide) g, hs3]
    rw [hc1, hc2]
  have huniv_card : ∀ g : ZMod 12,
      Multiset.addDiffCount (Finset.univ : Finset (ZMod 12)).val M₂ g = M₂.card := by
    intro g
    have hM₂sum : M₂ = ∑ x : ZMod 12, M₂.count x • ({x} : Multiset (ZMod 12)) := by
      refine Multiset.ext.mpr fun z ↦ ?_
      rw [Multiset.count_sum']; simp [Multiset.count_singleton]
    have hcard_eq : M₂.card = ∑ x : ZMod 12, M₂.count x := by
      conv_lhs => rw [hM₂sum]
      simp [Multiset.card_sum]
    conv_lhs => rw [hM₂sum]
    rw [Multiset.addDiffCount_sum_right, hcard_eq]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Multiset.addDiffCount_nsmul_right]
    have h1 : Multiset.addDiffCount (Finset.univ : Finset (ZMod 12)).val ({x} : Multiset (ZMod 12))
        g = 1 := by
      have hu : (Finset.univ : Finset (ZMod 12)).val =
          ∑ y : ZMod 12, ({y} : Multiset (ZMod 12)) := by
        refine Multiset.ext.mpr fun z ↦ ?_
        rw [Multiset.count_sum',
          Multiset.count_eq_one_of_mem (Finset.univ : Finset (ZMod 12)).nodup (Finset.mem_univ z)]
        rw [Finset.sum_eq_single z]
        · simp
        · intro y _ hyz; simp [hyz.symm]
        · intro hnz; exact absurd (Finset.mem_univ z) hnz
      rw [hu, Multiset.addDiffCount_sum_left]
      simp_rw [Multiset.addDiffCount_singleton]
      rw [Finset.sum_eq_single (g + x)]
      · simp
      · intro y _ hy
        have hne : y + -x ≠ g := fun h ↦ hy (by linear_combination h)
        simp [hne]
      · intro hnz; exact absurd (Finset.mem_univ _) hnz
    rw [h1, mul_one]
  have h12 : ∀ g : ZMod 12, Multiset.addDiffCount M₁ M₂ g = 90 := by
    intro g
    have hM₂c : M₂.card = 36 := by decide
    rw [hM₁, Multiset.addDiffCount_add_left, Multiset.addDiffCount_nsmul_left,
      Multiset.addDiffCount_add_left, huniv_card g, hM₂c]
    have hc1 : Multiset.addDiffCount B₃₀.val M₂ g = 9 := by
      rw [addDiffCount_block_periodic (p := 3) (c := 4) (by decide) B₃₀ M₂ hper2 0 hB₃₀
        (by decide) g, hs3]
    have hc2 : Multiset.addDiffCount B₃₆.val M₂ g = 9 := by
      rw [addDiffCount_block_periodic (p := 3) (c := 4) (by decide) B₃₆ M₂ hper2 6 hB₃₆
        (by decide) g, hs3]
    rw [hc1, hc2]
  have hmg : Multiset.IsNonDisjointMGPSEDF 12 3 ![12, 30, 36] ![M₀, M₁, M₂] := by
    refine Multiset.IsNonDisjointMGPSEDF.of_const (ZMod.card 12) (Fintype.card_fin 3) ?_ ?_
    · intro i; rcases finThree_eq i with rfl | rfl | rfl <;> decide
    · intro i j hij
      rcases finThree_eq i with rfl | rfl | rfl <;>
        rcases finThree_eq j with rfl | rfl | rfl
      · exact absurd rfl hij
      · exact ⟨30, h01⟩
      · exact ⟨36, h02⟩
      · exact ⟨30, fun g ↦ by
          change Multiset.addDiffCount M₁ M₀ g = 30
          rw [← neg_neg g, Multiset.addDiffCount_neg_comm, h01 (-g)]⟩
      · exact absurd rfl hij
      · exact ⟨90, h12⟩
      · exact ⟨36, fun g ↦ by
          change Multiset.addDiffCount M₂ M₀ g = 36
          rw [← neg_neg g, Multiset.addDiffCount_neg_comm, h02 (-g)]⟩
      · exact ⟨90, fun g ↦ by
          change Multiset.addDiffCount M₂ M₁ g = 90
          rw [← neg_neg g, Multiset.addDiffCount_neg_comm, h12 (-g)]⟩
      · exact absurd rfl hij
  have hmat : Multiset.mgpsedfLambdaMatrix 12 ![12, 30, 36] =
      !![0, 30, 36; 30, 0, 90; 36, 90, 0] := by
    ext i j
    simp only [Multiset.mgpsedfLambdaMatrix_apply]
    rcases finThree_eq i with rfl | rfl | rfl <;>
      rcases finThree_eq j with rfl | rfl | rfl <;> decide
  exact ⟨hmg, hmat⟩

/-- Example (`main.tex:236-239`): in `ZMod 13`, the two multisets `{1,2; 3,2; 4,2; 9,2; 10,2; 12,2}`
and `{2,3; 5,3; 6,3; 7,3; 8,3; 11,3}` form a classical `(13, 2; 12, 18)`-MGPSEDF and a classical
`(13, 2; 12, 18; 18, 18)`-MGSEDF. -/
theorem example_zmod13_classical_mgpsedf :
    let QR : Finset (ZMod 13) := {1, 3, 4, 9, 10, 12}
    let NQR : Finset (ZMod 13) := {2, 5, 6, 7, 8, 11}
    let M₀ : Multiset (ZMod 13) := ∑ a ∈ QR, Multiset.replicate 2 a
    let M₁ : Multiset (ZMod 13) := ∑ b ∈ NQR, Multiset.replicate 3 b
    Multiset.IsClassicalMGPSEDF 13 2 ![12, 18] ![M₀, M₁] ∧
      Multiset.IsClassicalMGSEDF 13 2 ![12, 18] ![18, 18] ![M₀, M₁] := by
  intro QR NQR M₀ M₁
  have hM₀ : M₀ = 2 • QR.val := by
    refine Multiset.ext.mpr fun x ↦ ?_; fin_cases x <;> decide
  have hM₁ : M₁ = 3 • NQR.val := by
    refine Multiset.ext.mpr fun x ↦ ?_; fin_cases x <;> decide
  have hQR_NQR : ∀ g : ZMod 13, g ≠ 0 → Finset.addDiffCount QR NQR g = 3 := by
    intro g hg; fin_cases g <;> first | exact absurd rfl hg | decide
  have hdisj : Disjoint M₀ M₁ := by
    rw [hM₀, hM₁, Multiset.disjoint_left]
    intro x hx₁ hx₂
    rw [Multiset.mem_nsmul] at hx₁ hx₂
    have hdisjF : Disjoint QR NQR := by decide
    exact Finset.disjoint_left.mp hdisjF hx₁.2 hx₂.2
  have hdiff01 : ∀ g : ZMod 13, g ≠ 0 → Multiset.addDiffCount M₀ M₁ g = 18 := by
    intro g hg
    rw [hM₀, hM₁, Multiset.addDiffCount_nsmul_left, Multiset.addDiffCount_nsmul_right,
      ← Finset.addDiffCount_eq_multiset_addDiffCount, hQR_NQR g hg]
  have hmc : Multiset.IsClassicalMGPSEDF 13 2 ![12, 18] ![M₀, M₁] := by
    rw [Multiset.isClassicalMGPSEDF_iff, ZMod.card 13, Fintype.card_fin]
    refine ⟨rfl, rfl, fun i ↦ by rcases finTwo_eq i with rfl | rfl <;> decide,
      ?_, fun i j hij ↦ ⟨18, ?_, ?_⟩⟩
    · intro i j hij
      rcases finTwo_eq i with rfl | rfl <;> rcases finTwo_eq j with rfl | rfl <;>
        first | exact absurd rfl hij | exact hdisj | exact hdisj.symm
    · rcases finTwo_eq i with rfl | rfl <;> rcases finTwo_eq j with rfl | rfl <;>
        first | exact absurd rfl hij | decide
    · intro g hg
      rcases finTwo_eq i with rfl | rfl <;> rcases finTwo_eq j with rfl | rfl
      · exact absurd rfl hij
      · exact hdiff01 g hg
      · rw [← neg_neg g, Multiset.addDiffCount_neg_comm]
        exact hdiff01 (-g) (neg_ne_zero.mpr hg)
      · exact absurd rfl hij
  have hmgs := hmc.isClassicalMGSEDF
  have hlam : (fun i : Fin 2 ↦ if 1 < 13 then
      ∑ j ∈ (Finset.univ : Finset (Fin 2)).erase i, (![12, 18] i * ![12, 18] j) / (13 - 1)
      else 0) = ![18, 18] := by
    ext i; rcases finTwo_eq i with rfl | rfl <;> decide
  rw [hlam] at hmgs
  exact ⟨hmc, hmgs⟩

/-- Theorem (`main.tex:249-252`): a classical SCEDF is equivalently a family of consecutive
2-block classical SEDFs. -/
theorem thm_scedf_iff_two_set_sedf {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {v m k lam : ℕ} {F : Fin m → Finset G} (hm2 : 2 ≤ m)
    (hdisj : Pairwise fun i j ↦ Disjoint (F i) (F j)) :
    IsStrongCircularEDF v m k lam F ↔
      ∀ j : Fin m, IsStrongEDF v 2 k lam ![F j, F (finSuccMod j)] :=
  Finset.isStrongCircularEDF_iff_two_set_sedf hm2 hdisj

/-- Theorem (`main.tex:255-257`): there exists no classical abelian `(v, m, k, lam)`-PSEDF with
`m ≥ 3` and `k ≥ 1`. -/
theorem thm_abelian_classical_psedf_nonexistence {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {ι : Type*} [Fintype ι] {v m k lam : ℕ} (hm3 : 3 ≤ m) (hk : 1 ≤ k)
    {F : ι → Finset G} (hF : IsPairwiseStrongEDF v m k lam F) : False :=
  hF.not_exists_of_addCommGroup hm3 hk

/-- Theorem (`main.tex:261-267`): two-block complement-union characterizations of non-disjoint and
classical GSEDFs. -/
theorem thm_gsedf_complement_union {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {v m : ℕ} {k : ι → ℕ} {F : ι → Finset G}
    (hv : Fintype.card G = v) (hm : Fintype.card ι = m) (hk : ∀ i : ι, #(F i) = k i) :
    (IsNonDisjointGSEDF v m k
        (fun i ↦ (k i * ∑ j ∈ (univ : Finset ι).erase i, k j) / v) F ↔
      ∀ i : ι, Multiset.IsNonDisjointMGPSEDF v 2
        ![k i, ∑ j ∈ (univ : Finset ι).erase i, k j]
        ![(F i).val, ∑ j ∈ (univ : Finset ι).erase i, (F j).val]) ∧
    (∀ lam : ι → ℕ,
      IsGeneralizedStrongEDF v m k lam F ↔
        ∀ i : ι, IsGeneralizedStrongEDF v 2 ![k i, ∑ j ∈ (univ : Finset ι).erase i, k j]
          (fun _ ↦ lam i) ![F i, (univ.erase i).biUnion F]) :=
  ⟨Finset.isNonDisjointGSEDF_iff_biUnion_mgpsedf hv hm hk,
    fun _ ↦ Finset.isGeneralizedStrongEDF_iff_biUnion_gsedf hv hm hk⟩

end

end Papers.arxiv_2403_16284
