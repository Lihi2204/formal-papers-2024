module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anina Gruica, Maria Montanucci, Ferdinando
   Zullo, "The Geometry of Codes for Random Access in DNA Storage", arXiv:2411.08924 (v1),
   https://arxiv.org/abs/2411.08924v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Basis.Defs
public import Papers.arxiv_2411_08924.Defs

import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Balanced Quasi-Arcs in Projective Planes

Balanced quasi-arcs in $\mathrm{PG}(2, F)$ from Section 3 (`\label{sec:quasi}`,
`main.tex:306-341, 400-402`) of Gruica, Montanucci, and Zullo (`arXiv:2411.08924v1`): fundamental
lines, non-collinearity, $\mathrm{PGL}_3(F)$ frame transport, Definition 3.1(iii) equivalence,
weight $0$, Remark 3.2, Proposition 3.3, and Remark 3.9.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_08924

section FundamentalLines
variable {F : Type*} [DivisionRing F]

theorem isFundamentalLine_fundamentalLine12 : IsFundamentalLine F (fundamentalLine12 F) :=
  (isFundamentalLine_def F _).mpr ⟨0, 1, by decide, fundamentalLine12_def F⟩
theorem isFundamentalLine_fundamentalLine23 : IsFundamentalLine F (fundamentalLine23 F) :=
  (isFundamentalLine_def F _).mpr ⟨1, 2, by decide, fundamentalLine23_def F⟩
theorem isFundamentalLine_fundamentalLine31 : IsFundamentalLine F (fundamentalLine31 F) :=
  (isFundamentalLine_def F _).mpr ⟨2, 0, by decide, fundamentalLine31_def F⟩

theorem isFundamentalLine_iff {ℓ : Set (PG 3 F)} : IsFundamentalLine F ℓ ↔
    ℓ = fundamentalLine12 F ∨ ℓ = fundamentalLine23 F ∨ ℓ = fundamentalLine31 F := by
  rw [isFundamentalLine_def]; refine ⟨fun ⟨i, j, hij, hEq⟩ ↦ ?_, ?_⟩
  · subst hEq; fin_cases i <;> fin_cases j <;> first
      | contradiction | exact Or.inl (fundamentalLine12_def F).symm
      | exact Or.inl ((projectiveLine_comm _ _).trans (fundamentalLine12_def F).symm)
      | exact Or.inr (Or.inl (fundamentalLine23_def F).symm)
      | exact Or.inr (Or.inl ((projectiveLine_comm _ _).trans (fundamentalLine23_def F).symm))
      | exact Or.inr (Or.inr (fundamentalLine31_def F).symm)
      | exact Or.inr (Or.inr ((projectiveLine_comm _ _).trans (fundamentalLine31_def F).symm))
  · rintro (rfl | rfl | rfl) <;> [exact ⟨0, 1, by decide, fundamentalLine12_def F⟩;
      exact ⟨1, 2, by decide, fundamentalLine23_def F⟩;
      exact ⟨2, 0, by decide, fundamentalLine31_def F⟩]

private lemma vec3_eq_sum_perm {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (v : Fin 3 → F) :
    v = v i • Pi.single i (1 : F) + v j • Pi.single j (1 : F) + v k • Pi.single k (1 : F) := by
  ext m; fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> simp_all

private lemma mem_projectiveLine_fundamental_iff {P : PG 3 F} {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    P ∈ projectiveLine (fundamentalPoint F i) (fundamentalPoint F j) ↔ P.rep k = 0 := by
  rw [mem_projectiveLine_iff, Projectivization.submodule_eq, Submodule.span_singleton_le_iff_mem,
    submodule_fundamentalPoint, submodule_fundamentalPoint]
  refine ⟨fun h ↦ ?_, fun hk0 ↦ ?_⟩
  · rcases Submodule.mem_sup.mp h with ⟨_, hx, _, hy, hEq⟩
    rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
    rcases Submodule.mem_span_singleton.mp hy with ⟨b, rfl⟩
    simpa [Pi.single_eq_of_ne hik.symm, Pi.single_eq_of_ne hjk.symm] using (congr_fun hEq k).symm
  · have hv : P.rep = P.rep i • Pi.single i (1 : F) + P.rep j • Pi.single j (1 : F) := by
      conv_lhs => rw [vec3_eq_sum_perm hij hik hjk P.rep, hk0, zero_smul, add_zero]
    exact hv ▸ Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
      (Submodule.smul_mem _ _ (Submodule.subset_span rfl))

@[simp] theorem mem_fundamentalLine12_iff {P : PG 3 F} : P ∈ fundamentalLine12 F ↔ P.rep 2 = 0 :=
  fundamentalLine12_def F ▸ mem_projectiveLine_fundamental_iff (by decide) (by decide) (by decide)
@[simp] theorem mem_fundamentalLine23_iff {P : PG 3 F} : P ∈ fundamentalLine23 F ↔ P.rep 0 = 0 :=
  fundamentalLine23_def F ▸ mem_projectiveLine_fundamental_iff (by decide) (by decide) (by decide)
@[simp] theorem mem_fundamentalLine31_iff {P : PG 3 F} : P ∈ fundamentalLine31 F ↔ P.rep 1 = 0 :=
  fundamentalLine31_def F ▸ mem_projectiveLine_fundamental_iff (by decide) (by decide) (by decide)

@[simp] private lemma rep_mk_eq_zero_iff {k : ℕ} (v : Fin k → F) (hv : v ≠ 0) (j : Fin k) :
    (Projectivization.mk F v hv).rep j = 0 ↔ v j = 0 := by
  have hEq := Projectivization.mk_rep (Projectivization.mk F v hv)
  rw [Projectivization.mk_eq_mk_iff] at hEq; rcases hEq with ⟨u, hu⟩
  rw [← hu, Pi.smul_apply, Units.smul_def, smul_eq_mul, mul_eq_zero, or_iff_right u.ne_zero]
@[simp] theorem rep_fundamentalPoint_eq_zero_iff {k : ℕ} (i j : Fin k) :
    (fundamentalPoint F i).rep j = 0 ↔ j ≠ i := by
  rw [fundamentalPoint_def, rep_mk_eq_zero_iff, Pi.single_apply, ite_eq_right_iff]
  exact ⟨fun h hji ↦ one_ne_zero (h hji), fun hne hji ↦ (hne hji).elim⟩

private lemma eq_fundamentalPoint_iff_coords {P : PG 3 F} {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    P = fundamentalPoint F i ↔ P.rep j = 0 ∧ P.rep k = 0 := by
  refine ⟨fun h ↦ h ▸ ⟨(rep_fundamentalPoint_eq_zero_iff i j).mpr hij.symm,
      (rep_fundamentalPoint_eq_zero_iff i k).mpr hik.symm⟩, fun ⟨hj, hk⟩ ↦ ?_⟩
  have hrep : P.rep = P.rep i • Pi.single i (1 : F) := by
    conv_lhs => rw [vec3_eq_sum_perm hij hik hjk P.rep, hj, hk, zero_smul, zero_smul, add_zero,
      add_zero]
  rw [← P.mk_rep, fundamentalPoint_def, Projectivization.mk_eq_mk_iff]
  exact ⟨Units.mk0 (P.rep i) fun hi ↦ P.rep_ne_zero (by rw [hrep, hi, zero_smul]), hrep.symm⟩

theorem eq_fundamentalPoint_zero_iff {P : PG 3 F} :
    P = fundamentalPoint F 0 ↔ P.rep 1 = 0 ∧ P.rep 2 = 0 :=
  eq_fundamentalPoint_iff_coords (by decide) (by decide) (by decide)
theorem eq_fundamentalPoint_one_iff {P : PG 3 F} :
    P = fundamentalPoint F 1 ↔ P.rep 0 = 0 ∧ P.rep 2 = 0 :=
  eq_fundamentalPoint_iff_coords (by decide) (by decide) (by decide)
theorem eq_fundamentalPoint_two_iff {P : PG 3 F} :
    P = fundamentalPoint F 2 ↔ P.rep 0 = 0 ∧ P.rep 1 = 0 :=
  eq_fundamentalPoint_iff_coords (by decide) (by decide) (by decide)

@[simp] theorem fundamentalLine12_inter_fundamentalLine23 :
    fundamentalLine12 F ∩ fundamentalLine23 F = {fundamentalPoint F 1} := by
  ext P; simp [eq_fundamentalPoint_one_iff, and_comm]
@[simp] theorem fundamentalLine23_inter_fundamentalLine31 :
    fundamentalLine23 F ∩ fundamentalLine31 F = {fundamentalPoint F 2} := by
  ext P; simp [eq_fundamentalPoint_two_iff]
@[simp] theorem fundamentalLine31_inter_fundamentalLine12 :
    fundamentalLine31 F ∩ fundamentalLine12 F = {fundamentalPoint F 0} := by
  ext P; simp [eq_fundamentalPoint_zero_iff]

theorem mem_fundamentalPointSet_three_iff {P : PG 3 F} : P ∈ fundamentalPointSet F 3 ↔
    P = fundamentalPoint F 0 ∨ P = fundamentalPoint F 1 ∨ P = fundamentalPoint F 2 := by
  rw [mem_fundamentalPointSet_iff, isFundamentalPoint_iff]
  refine ⟨fun ⟨i, h⟩ ↦ by fin_cases i <;> simp [h], ?_⟩
  rintro (rfl | rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]
end FundamentalLines

section BalancedQuasiArcTheory
variable {F : Type*} [Field F]

theorem isProjectiveLine_fundamentalLine12 : IsProjectiveLine (fundamentalLine12 F) :=
  (fundamentalLine12_def F).symm ▸
    isProjectiveLine_projectiveLine (fundamentalPoint_injective.ne (by decide))
theorem isProjectiveLine_fundamentalLine23 : IsProjectiveLine (fundamentalLine23 F) :=
  (fundamentalLine23_def F).symm ▸
    isProjectiveLine_projectiveLine (fundamentalPoint_injective.ne (by decide))
theorem isProjectiveLine_fundamentalLine31 : IsProjectiveLine (fundamentalLine31 F) :=
  (fundamentalLine31_def F).symm ▸
    isProjectiveLine_projectiveLine (fundamentalPoint_injective.ne (by decide))

theorem eq_of_mem_of_isProjectiveLine {k : ℕ} {ℓ₁ ℓ₂ : Set (PG k F)} (hℓ₁ : IsProjectiveLine ℓ₁)
    (hℓ₂ : IsProjectiveLine ℓ₂) (hne : ℓ₁ ≠ ℓ₂) {P Q : PG k F}
    (hP₁ : P ∈ ℓ₁) (hP₂ : P ∈ ℓ₂) (hQ₁ : Q ∈ ℓ₁) (hQ₂ : Q ∈ ℓ₂) : P = Q := by
  by_contra hPQ; exact hne ((projectiveLine_eq_of_isProjectiveLine hℓ₁ hPQ hP₁ hQ₁).symm.trans
    (projectiveLine_eq_of_isProjectiveLine hℓ₂ hPQ hP₂ hQ₂))

theorem isProjectiveLine_ne_univ {ℓ : Set (PG 3 F)} (hℓ : IsProjectiveLine ℓ) : ℓ ≠ Set.univ := by
  rcases (isProjectiveLine_def ℓ).mp hℓ with ⟨W, hWdim, rfl⟩; intro hEq
  have hm (i : Fin 3) : Pi.single i (1 : F) ∈ W := (hEq.symm ▸ Set.mem_univ (fundamentalPoint F i))
    (by rw [submodule_fundamentalPoint]; exact Submodule.subset_span rfl)
  have htop : W = ⊤ := eq_top_iff.mpr fun v _ ↦
    vec3_eq_sum_perm (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) v ▸
      Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (hm 0))
        (Submodule.smul_mem _ _ (hm 1))) (Submodule.smul_mem _ _ (hm 2))
  rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin] at hWdim; omega

private lemma projectiveSpan_subset_of_isProjectiveLine {k : ℕ} {ℓ A : Set (PG k F)}
    (hℓ : IsProjectiveLine ℓ) (hA : A ⊆ ℓ) : projectiveSpan A ⊆ ℓ := by
  rcases (isProjectiveLine_def ℓ).mp hℓ with ⟨W, _, rfl⟩
  exact fun _ hP ↦ (mem_projectiveSpan_iff.mp hP).trans (iSup₂_le fun _ hQ ↦ hA hQ)

private lemma projectiveSpan_triple_eq_univ_of_not_mem_projectiveLine {P₁ P₂ P₃ : PG 3 F}
    (h12 : P₁ ≠ P₂) (hnot : P₃ ∉ projectiveLine P₁ P₂) :
    projectiveSpan ({P₁, P₂, P₃} : Set (PG 3 F)) = Set.univ := by
  rw [mem_projectiveLine_iff] at hnot
  let W12 : Submodule F (Fin 3 → F) := P₁.submodule ⊔ P₂.submodule
  have hdim12 : Module.finrank F W12 = 2 := by
    change Module.finrank F (P₁.submodule ⊔ P₂.submodule : Submodule F (Fin 3 → F)) = 2
    rw [Projectivization.submodule_eq, Projectivization.submodule_eq, ← Submodule.span_union,
      Set.singleton_union, ← Matrix.range_cons_cons_empty,
      finrank_span_eq_card (Projectivization.linearIndependent_pair_iff_ne.mpr h12),
      Fintype.card_fin]
  have hrel := Submodule.finrank_sup_add_finrank_inf_eq W12 P₃.submodule
  have hP₃ : Module.finrank F P₃.submodule = 1 := Projectivization.finrank_submodule P₃
  have hle : Module.finrank F (W12 ⊓ P₃.submodule : Submodule F (Fin 3 → F)) ≤ 1 :=
    hP₃ ▸ Submodule.finrank_mono inf_le_right
  have hne : Module.finrank F (W12 ⊓ P₃.submodule : Submodule F (Fin 3 → F)) ≠ 1 := fun h1 ↦
    hnot (le_inf_iff.mp (Submodule.eq_of_le_of_finrank_eq inf_le_right (h1.trans hP₃.symm)).ge).1
  have htop : (W12 ⊔ P₃.submodule : Submodule F (Fin 3 → F)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_pi, Fintype.card_fin]; omega)
  ext P; simp only [mem_projectiveSpan_iff, Set.mem_univ, iff_true]
  rw [Set.insert_comm P₁ P₂, iSup_insert, iSup_insert, iSup_singleton, ← sup_assoc,
    sup_comm P₂.submodule P₁.submodule]; exact htop.symm ▸ le_top

private lemma not_projectiveSpan_pair_eq_univ (P₁ P₂ : PG 3 F) :
    projectiveSpan ({P₁, P₂} : Set (PG 3 F)) ≠ Set.univ := by
  by_cases h : P₁ = P₂
  · subst h; rw [Set.pair_eq_singleton, projectiveSpan_singleton]; intro hEq
    exact fundamentalPoint_injective.ne (by decide)
      ((hEq ▸ Set.mem_univ (fundamentalPoint F (k := 3) 0)).trans
        (hEq ▸ Set.mem_univ (fundamentalPoint F (k := 3) 1)).symm)
  · exact projectiveLine_def P₁ P₂ ▸ isProjectiveLine_ne_univ (isProjectiveLine_projectiveLine h)

theorem projectiveSpan_triple_eq_univ_iff {E₁ E₂ E₃ : PG 3 F} :
    projectiveSpan ({E₁, E₂, E₃} : Set (PG 3 F)) = Set.univ ↔ E₁ ≠ E₂ ∧ E₁ ≠ E₃ ∧ E₂ ≠ E₃ ∧
      ¬∃ ℓ : Set (PG 3 F), IsProjectiveLine ℓ ∧ ({E₁, E₂, E₃} : Set (PG 3 F)) ⊆ ℓ := by
  refine ⟨fun hspan ↦ ⟨?_, ?_, ?_, ?_⟩, fun ⟨h12, _, _, hno⟩ ↦ ?_⟩
  · rintro rfl; exact not_projectiveSpan_pair_eq_univ E₁ E₃ (by simpa using hspan)
  · rintro rfl; have hp : ({E₁, E₂, E₁} : Set (PG 3 F)) = {E₁, E₂} := by ext; simp [or_comm]
    exact not_projectiveSpan_pair_eq_univ E₁ E₂ (hp ▸ hspan)
  · rintro rfl; exact not_projectiveSpan_pair_eq_univ E₁ E₂ (by simpa using hspan)
  · rintro ⟨ℓ, hℓ, hsub⟩; exact isProjectiveLine_ne_univ hℓ
      (Set.eq_univ_of_univ_subset (hspan ▸ projectiveSpan_subset_of_isProjectiveLine hℓ hsub))
  · refine projectiveSpan_triple_eq_univ_of_not_mem_projectiveLine h12 fun hm ↦
      hno ⟨projectiveLine E₁ E₂, isProjectiveLine_projectiveLine h12, fun Q hQ ↦ ?_⟩
    rcases hQ with (hQ | hQ | hQ) <;> subst Q <;>
      [exact left_mem_projectiveLine _ _; exact right_mem_projectiveLine _ _; exact hm]

private lemma top_le_span_triple_rep {E₁ E₂ E₃ : PG 3 F}
    (hE : projectiveSpan ({E₁, E₂, E₃} : Set (PG 3 F)) = Set.univ) :
    ⊤ ≤ Submodule.span F (Set.range ![E₁.rep, E₂.rep, E₃.rep]) := fun v _ ↦ by
  have hm (i : Fin 3) : Pi.single i (1 : F) ∈
      Submodule.span F (Set.range ![E₁.rep, E₂.rep, E₃.rep]) := by
    have hle : (fundamentalPoint F i).submodule ≤
        Submodule.span F (Set.range ![E₁.rep, E₂.rep, E₃.rep]) :=
      (mem_projectiveSpan_iff.mp (hE.symm ▸ Set.mem_univ _)).trans (iSup₂_le fun Q hQ ↦ by
        rw [Projectivization.submodule_eq, Submodule.span_singleton_le_iff_mem]
        rcases hQ with (hQ | hQ | hQ) <;> subst Q <;> [exact Submodule.subset_span ⟨0, rfl⟩;
          exact Submodule.subset_span ⟨1, rfl⟩; exact Submodule.subset_span ⟨2, rfl⟩])
    rwa [submodule_fundamentalPoint, Submodule.span_singleton_le_iff_mem] at hle
  exact vec3_eq_sum_perm (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) v ▸
    Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (hm 0))
      (Submodule.smul_mem _ _ (hm 1))) (Submodule.smul_mem _ _ (hm 2))

/-- Basis of $F^3$ formed by the representatives of three non-collinear projective points. -/
noncomputable def frameBasis {E₁ E₂ E₃ : PG 3 F}
    (hE : projectiveSpan ({E₁, E₂, E₃} : Set (PG 3 F)) = Set.univ) :
    Module.Basis (Fin 3) F (Fin 3 → F) :=
  basisOfTopLeSpanOfCardEqFinrank ![E₁.rep, E₂.rep, E₃.rep] (top_le_span_triple_rep hE)
    (by rw [Module.finrank_pi, Fintype.card_fin])
@[simp] theorem coe_frameBasis {E₁ E₂ E₃ : PG 3 F}
    (hE : projectiveSpan ({E₁, E₂, E₃} : Set (PG 3 F)) = Set.univ) :
    ⇑(frameBasis hE) = ![E₁.rep, E₂.rep, E₃.rep] := by
  unfold frameBasis; exact coe_basisOfTopLeSpanOfCardEqFinrank _ _ _

/-- Linear equivalence sending the representatives of $E_1, E_2, E_3$ to the standard basis. -/
noncomputable def frameLinearEquiv {E₁ E₂ E₃ : PG 3 F}
    (hE : projectiveSpan ({E₁, E₂, E₃} : Set (PG 3 F)) = Set.univ) :
    (Fin 3 → F) ≃ₗ[F] (Fin 3 → F) :=
  (frameBasis hE).equiv (Pi.basisFun F (Fin 3)) (Equiv.refl (Fin 3))
theorem frameLinearEquiv_def {E₁ E₂ E₃ : PG 3 F}
    (hE : projectiveSpan ({E₁, E₂, E₃} : Set (PG 3 F)) = Set.univ) :
    frameLinearEquiv hE = (frameBasis hE).equiv (Pi.basisFun F (Fin 3)) (Equiv.refl (Fin 3)) := by
  unfold frameLinearEquiv; rfl

private lemma frameLinearEquiv_rep_apply {E₁ E₂ E₃ : PG 3 F}
    (hE : projectiveSpan ({E₁, E₂, E₃} : Set (PG 3 F)) = Set.univ) (i : Fin 3) :
    frameLinearEquiv hE (![E₁.rep, E₂.rep, E₃.rep] i) = Pi.single i (1 : F) := by
  rw [← coe_frameBasis hE, frameLinearEquiv_def, Module.Basis.equiv_apply, Equiv.refl_apply,
    Pi.basisFun_apply]
@[simp] theorem frameLinearEquiv_rep_first {E₁ E₂ E₃ : PG 3 F}
    (hE : projectiveSpan ({E₁, E₂, E₃} : Set (PG 3 F)) = Set.univ) :
    frameLinearEquiv hE E₁.rep = Pi.single 0 (1 : F) := frameLinearEquiv_rep_apply hE 0
@[simp] theorem frameLinearEquiv_rep_second {E₁ E₂ E₃ : PG 3 F}
    (hE : projectiveSpan ({E₁, E₂, E₃} : Set (PG 3 F)) = Set.univ) :
    frameLinearEquiv hE E₂.rep = Pi.single 1 (1 : F) := frameLinearEquiv_rep_apply hE 1
@[simp] theorem frameLinearEquiv_rep_third {E₁ E₂ E₃ : PG 3 F}
    (hE : projectiveSpan ({E₁, E₂, E₃} : Set (PG 3 F)) = Set.univ) :
    frameLinearEquiv hE E₃.rep = Pi.single 2 (1 : F) := frameLinearEquiv_rep_apply hE 2

private lemma map_symm_map_eq {k : ℕ} (e : (Fin k → F) ≃ₗ[F] (Fin k → F)) (P : PG k F) :
    Projectivization.map e.symm.toLinearMap e.symm.injective
      (Projectivization.map e.toLinearMap e.injective P) = P := by
  conv_lhs => rw [← P.mk_rep]
  rw [Projectivization.map_mk, Projectivization.map_mk]; conv_rhs => rw [← P.mk_rep]
  rw [Projectivization.mk_eq_mk_iff']; exact ⟨1, by simp⟩
private noncomputable def pgEquiv {k : ℕ} (e : (Fin k → F) ≃ₗ[F] (Fin k → F)) : PG k F ≃ PG k F :=
  ⟨Projectivization.map e.toLinearMap e.injective,
    Projectivization.map e.symm.toLinearMap e.symm.injective,
    map_symm_map_eq e, map_symm_map_eq e.symm⟩
@[simp] private lemma coe_pgEquiv {k : ℕ} (e : (Fin k → F) ≃ₗ[F] (Fin k → F)) :
    ⇑(pgEquiv e) = Projectivization.map e.toLinearMap e.injective := rfl
@[simp] private lemma symm_pgEquiv {k : ℕ} (e : (Fin k → F) ≃ₗ[F] (Fin k → F)) :
    (pgEquiv e).symm = pgEquiv e.symm := rfl
private lemma submodule_projectivizationMap {k : ℕ} (e : (Fin k → F) ≃ₗ[F] (Fin k → F))
    (P : PG k F) : (Projectivization.map e.toLinearMap e.injective P).submodule =
      P.submodule.map e.toLinearMap := by
  conv_lhs => rw [← P.mk_rep]
  rw [Projectivization.map_mk, Projectivization.submodule_mk, Projectivization.submodule_eq,
    Submodule.map_span, Set.image_singleton]

theorem image_projectivizationMap_projectiveSpan {k : ℕ} (e : (Fin k → F) ≃ₗ[F] (Fin k → F))
    (A : Set (PG k F)) : Projectivization.map e.toLinearMap e.injective '' projectiveSpan A =
      projectiveSpan (Projectivization.map e.toLinearMap e.injective '' A) := by
  have hsub (e' : (Fin k → F) ≃ₗ[F] (Fin k → F)) (B : Set (PG k F)) :
      Projectivization.map e'.toLinearMap e'.injective '' projectiveSpan B ⊆
        projectiveSpan (Projectivization.map e'.toLinearMap e'.injective '' B) := by
    rintro _ ⟨P, hP, rfl⟩; rw [mem_projectiveSpan_iff] at hP ⊢
    rw [iSup_image, submodule_projectivizationMap]; refine (Submodule.map_mono hP).trans ?_
    rw [Submodule.map_iSup]; refine iSup_le fun R ↦ ?_; rw [Submodule.map_iSup]
    exact iSup_le fun hR ↦ (submodule_projectivizationMap e' R).symm.le.trans
      (le_biSup (fun T ↦ (Projectivization.map e'.toLinearMap e'.injective T).submodule) hR)
  refine Set.Subset.antisymm (hsub e A) fun Q hQ ↦ ?_
  have hQ' := hsub e.symm _ (Set.mem_image_of_mem _ hQ)
  rw [← coe_pgEquiv e, ← coe_pgEquiv e.symm, ← symm_pgEquiv, Equiv.symm_image_image] at hQ'
  exact ⟨_, hQ', (pgEquiv e).apply_symm_apply Q⟩

theorem image_projectivizationMap_projectiveLine {k : ℕ} (e : (Fin k → F) ≃ₗ[F] (Fin k → F))
    (P₁ P₂ : PG k F) : Projectivization.map e.toLinearMap e.injective '' projectiveLine P₁ P₂ =
      projectiveLine (Projectivization.map e.toLinearMap e.injective P₁)
        (Projectivization.map e.toLinearMap e.injective P₂) := by
  rw [projectiveLine_def, projectiveLine_def, image_projectivizationMap_projectiveSpan,
    Set.image_insert_eq, Set.image_singleton]

theorem isProjectiveLine_image_projectivizationMap_iff {k : ℕ}
    (e : (Fin k → F) ≃ₗ[F] (Fin k → F)) {ℓ : Set (PG k F)} :
    IsProjectiveLine (Projectivization.map e.toLinearMap e.injective '' ℓ) ↔
      IsProjectiveLine ℓ := by
  have hfwd (e' : (Fin k → F) ≃ₗ[F] (Fin k → F)) {L : Set (PG k F)} (hL : IsProjectiveLine L) :
      IsProjectiveLine (Projectivization.map e'.toLinearMap e'.injective '' L) := by
    rcases (isProjectiveLine_def L).mp hL with ⟨W, hWdim, rfl⟩
    refine (isProjectiveLine_def _).mpr
      ⟨W.map e'.toLinearMap, (LinearEquiv.finrank_map_eq e' W).trans hWdim, ?_⟩
    ext Q; refine ⟨fun ⟨P, hP, hEq⟩ ↦ hEq ▸
      by simpa [submodule_projectivizationMap] using Submodule.map_mono hP, fun hQ ↦ ?_⟩
    refine ⟨(pgEquiv e').symm Q, fun v hv ↦ ?_, (pgEquiv e').apply_symm_apply Q⟩
    have hQ' : ((pgEquiv e') ((pgEquiv e').symm Q)).submodule ≤ W.map e'.toLinearMap := by
      rw [Equiv.apply_symm_apply]; exact hQ
    rw [coe_pgEquiv, submodule_projectivizationMap] at hQ'
    rcases hQ' ⟨v, hv, rfl⟩ with ⟨w, hw, hwEq⟩; exact e'.injective hwEq ▸ hw
  exact ⟨fun h ↦ by simpa only [← coe_pgEquiv e, ← coe_pgEquiv e.symm, ← symm_pgEquiv,
    Equiv.symm_image_image] using hfwd e.symm h, hfwd e⟩

private lemma projectivizationMap_eq_fundamentalPoint {E₁ E₂ E₃ P : PG 3 F}
    (hE : projectiveSpan ({E₁, E₂, E₃} : Set (PG 3 F)) = Set.univ) {i : Fin 3}
    (hrep : frameLinearEquiv hE P.rep = Pi.single i (1 : F)) :
    Projectivization.map (frameLinearEquiv hE).toLinearMap (frameLinearEquiv hE).injective P =
      fundamentalPoint F i := by
  conv_lhs => arg 3; rw [← P.mk_rep]
  rw [Projectivization.map_mk, fundamentalPoint_def, Projectivization.mk_eq_mk_iff']
  exact ⟨1, by simp [hrep]⟩
@[simp] theorem projectivizationMap_frameLinearEquiv_first {E₁ E₂ E₃ : PG 3 F}
    (hE : projectiveSpan ({E₁, E₂, E₃} : Set (PG 3 F)) = Set.univ) :
    Projectivization.map (frameLinearEquiv hE).toLinearMap (frameLinearEquiv hE).injective E₁ =
      fundamentalPoint F 0 := projectivizationMap_eq_fundamentalPoint hE (by simp)
@[simp] theorem projectivizationMap_frameLinearEquiv_second {E₁ E₂ E₃ : PG 3 F}
    (hE : projectiveSpan ({E₁, E₂, E₃} : Set (PG 3 F)) = Set.univ) :
    Projectivization.map (frameLinearEquiv hE).toLinearMap (frameLinearEquiv hE).injective E₂ =
      fundamentalPoint F 1 := projectivizationMap_eq_fundamentalPoint hE (by simp)
@[simp] theorem projectivizationMap_frameLinearEquiv_third {E₁ E₂ E₃ : PG 3 F}
    (hE : projectiveSpan ({E₁, E₂, E₃} : Set (PG 3 F)) = Set.univ) :
    Projectivization.map (frameLinearEquiv hE).toLinearMap (frameLinearEquiv hE).injective E₃ =
      fundamentalPoint F 2 := projectivizationMap_eq_fundamentalPoint hE (by simp)

private lemma span_triple_pgEquiv (e : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) {A B C : PG 3 F}
    (h : projectiveSpan ({A, B, C} : Set (PG 3 F)) = Set.univ) :
    projectiveSpan ({pgEquiv e A, pgEquiv e B, pgEquiv e C} : Set (PG 3 F)) = Set.univ := by
  have himg := image_projectivizationMap_projectiveSpan e ({A, B, C} : Set (PG 3 F))
  rw [← coe_pgEquiv, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton, h,
    Set.image_univ_of_surjective (pgEquiv e).surjective] at himg; exact himg.symm

private def generalPart (E₁ E₂ E₃ : PG 3 F) (G G₁ G₂ G₃ : Finset (PG 3 F)) (x : ℕ)
    (tail : Prop) : Prop :=
  (G : Set (PG 3 F)) = ({E₁, E₂, E₃} : Set (PG 3 F)) ∪ (G₁ : Set (PG 3 F)) ∪
      (G₂ : Set (PG 3 F)) ∪ (G₃ : Set (PG 3 F)) ∧
  Disjoint ({E₁, E₂, E₃} : Set (PG 3 F)) (G₁ : Set (PG 3 F)) ∧
  Disjoint ({E₁, E₂, E₃} : Set (PG 3 F)) (G₂ : Set (PG 3 F)) ∧
  Disjoint ({E₁, E₂, E₃} : Set (PG 3 F)) (G₃ : Set (PG 3 F)) ∧
  G₁.card = x ∧ G₂.card = x ∧ G₃.card = x ∧ (G₁ : Set (PG 3 F)) ⊆ projectiveLine E₁ E₂ ∧
  (G₂ : Set (PG 3 F)) ⊆ projectiveLine E₂ E₃ ∧ (G₃ : Set (PG 3 F)) ⊆ projectiveLine E₃ E₁ ∧ tail

private lemma generalPart_map (e : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F))
    {E₁ E₂ E₃ : PG 3 F} {G G₁ G₂ G₃ : Finset (PG 3 F)} {x : ℕ} {t t' : Prop}
    (ht : t → t') (h : generalPart E₁ E₂ E₃ G G₁ G₂ G₃ x t) :
    generalPart (pgEquiv e E₁) (pgEquiv e E₂) (pgEquiv e E₃)
      (G.map (pgEquiv e).toEmbedding) (G₁.map (pgEquiv e).toEmbedding)
      (G₂.map (pgEquiv e).toEmbedding) (G₃.map (pgEquiv e).toEmbedding) x t' := by
  let φ := pgEquiv e; rcases h with ⟨hG, hd₁, hd₂, hd₃, hc₁, hc₂, hc₃, hs₁, hs₂, hs₃, htail⟩
  have hd {H : Finset (PG 3 F)}
      (hdH : Disjoint ({E₁, E₂, E₃} : Set (PG 3 F)) (H : Set (PG 3 F))) :
      Disjoint ({φ E₁, φ E₂, φ E₃} : Set (PG 3 F)) (H.map φ.toEmbedding : Set (PG 3 F)) := by
    simpa only [Finset.coe_map, Equiv.coe_toEmbedding, Set.image_insert_eq, Set.image_singleton]
      using Set.disjoint_image_of_injective φ.injective hdH
  have hs {A B} {H : Finset (PG 3 F)} (hsH : (H : Set (PG 3 F)) ⊆ projectiveLine A B) :
      (H.map φ.toEmbedding : Set (PG 3 F)) ⊆ projectiveLine (φ A) (φ B) := by
    rw [Finset.coe_map, Equiv.coe_toEmbedding, coe_pgEquiv,
      ← image_projectivizationMap_projectiveLine]; exact Set.image_mono hsH
  exact ⟨by simp only [Finset.coe_map, Equiv.coe_toEmbedding, hG, Set.image_union,
    Set.image_insert_eq, Set.image_singleton], hd hd₁, hd hd₂, hd hd₃,
    by simpa, by simpa, by simpa, hs hs₁, hs hs₂, hs hs₃, ht htail⟩

private lemma map_isGeneralBalancedQuasiArcWith {E₁ E₂ E₃ : PG 3 F}
    (e : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) {G : Finset (PG 3 F)} {x : ℕ}
    (h : IsGeneralBalancedQuasiArcWith E₁ E₂ E₃ G x) :
    IsGeneralBalancedQuasiArcWith (pgEquiv e E₁) (pgEquiv e E₂) (pgEquiv e E₃)
      (G.map (pgEquiv e).toEmbedding) x := by
  let φ := pgEquiv e; rw [isGeneralBalancedQuasiArcWith_def] at h ⊢
  rcases h with
    ⟨hE, G₁, G₂, G₃, hG, hd₁, hd₂, hd₃, hd12, hd23, hd31, hc₁, hc₂, hc₃, hs₁, hs₂, hs₃, hsec⟩
  rcases generalPart_map e id ⟨hG, hd₁, hd₂, hd₃, hc₁, hc₂, hc₃, hs₁, hs₂, hs₃, trivial⟩
    with ⟨hG', hd₁', hd₂', hd₃', hc₁', hc₂', hc₃', hs₁', hs₂', hs₃', -⟩
  refine ⟨span_triple_pgEquiv e hE, G₁.map φ.toEmbedding, G₂.map φ.toEmbedding,
    G₃.map φ.toEmbedding, hG', hd₁', hd₂', hd₃', (Finset.disjoint_map _).mpr hd12,
    (Finset.disjoint_map _).mpr hd23, (Finset.disjoint_map _).mpr hd31, hc₁', hc₂', hc₃',
    hs₁', hs₂', hs₃', fun ℓ hℓ hne12 hne23 hne31 S hSG hSℓ ↦ ?_⟩
  have hne (A B) (hne' : ℓ ≠ projectiveLine (φ A) (φ B)) : φ.symm '' ℓ ≠ projectiveLine A B :=
    fun hEq ↦ hne' (by
      have himg := congr_arg (φ '' ·) hEq
      rwa [φ.image_symm_image, show ⇑φ = Projectivization.map e.toLinearMap e.injective from rfl,
        image_projectivizationMap_projectiveLine] at himg)
  have hSsub : S.map φ.symm.toEmbedding ⊆ G := fun P hP ↦ by
    rcases Finset.mem_map.mp hP with ⟨Q, hQ, rfl⟩
    rcases Finset.mem_map.mp (hSG hQ) with ⟨R, hR, rfl⟩; exact (φ.symm_apply_apply R).symm ▸ hR
  simpa using hsec (φ.symm '' ℓ) ((isProjectiveLine_image_projectivizationMap_iff e.symm).mpr hℓ)
    (hne E₁ E₂ hne12) (hne E₂ E₃ hne23) (hne E₃ E₁ hne31) (S.map φ.symm.toEmbedding) hSsub
    (by rw [Finset.coe_map]; exact Set.image_mono hSℓ)

private lemma triple_fundamentalPoint_eq_set :
    ({fundamentalPoint F 0, fundamentalPoint F 1, fundamentalPoint F 2} : Set (PG 3 F)) =
      fundamentalPointSet F 3 := by
  ext P; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, mem_fundamentalPointSet_three_iff]
private lemma map_symm_map_finset (e : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) (G : Finset (PG 3 F)) :
    (G.map (pgEquiv e).toEmbedding).map (pgEquiv e.symm).toEmbedding = G := by
  ext P; simp [pgEquiv, map_symm_map_eq]

theorem isGeneralBalancedQuasiArcWith_iff_map {E₁ E₂ E₃ : PG 3 F}
    (hE : projectiveSpan ({E₁, E₂, E₃} : Set (PG 3 F)) = Set.univ) (G : Finset (PG 3 F)) (x : ℕ) :
    IsGeneralBalancedQuasiArcWith E₁ E₂ E₃ G x ↔ IsBalancedQuasiArc
      (G.map ⟨Projectivization.map (frameLinearEquiv hE).toLinearMap
        (frameLinearEquiv hE).injective, Projectivization.map_injective _ _⟩) x := by
  have hbase (H : Finset (PG 3 F)) : IsBalancedQuasiArc H x ↔ IsGeneralBalancedQuasiArcWith
      (fundamentalPoint F 0) (fundamentalPoint F 1) (fundamentalPoint F 2) H x := by
    have hsp : projectiveSpan ({fundamentalPoint F 0, fundamentalPoint F 1,
        fundamentalPoint F 2} : Set (PG 3 F)) = Set.univ := by
      rw [triple_fundamentalPoint_eq_set, fundamentalPointSet_def,
        projectiveSpan_range_fundamentalPoint]
    rw [isBalancedQuasiArc_def, isGeneralBalancedQuasiArcWith_def, and_iff_right hsp]
    refine exists_congr fun G₁ ↦ exists_congr fun G₂ ↦ exists_congr fun G₃ ↦ ?_
    rw [isBalancedQuasiArcPartition_def, triple_fundamentalPoint_eq_set, ← fundamentalLine12_def,
      ← fundamentalLine23_def, ← fundamentalLine31_def]
    simp only [isFundamentalLine_iff, not_or, and_imp]
  change IsGeneralBalancedQuasiArcWith E₁ E₂ E₃ G x ↔
    IsBalancedQuasiArc (G.map (pgEquiv (frameLinearEquiv hE)).toEmbedding) x
  rw [hbase, ← projectivizationMap_frameLinearEquiv_first hE,
    ← projectivizationMap_frameLinearEquiv_second hE,
    ← projectivizationMap_frameLinearEquiv_third hE, ← coe_pgEquiv]
  exact ⟨map_isGeneralBalancedQuasiArcWith _, fun h ↦ by
    simpa only [coe_pgEquiv, map_symm_map_eq (frameLinearEquiv hE),
      map_symm_map_finset (frameLinearEquiv hE) G] using
      map_isGeneralBalancedQuasiArcWith (frameLinearEquiv hE).symm h⟩

private lemma eq_of_inter_singleton {A B : Set (PG 3 F)} {Q P : PG 3 F}
    (hEq : A ∩ B = {Q}) (ha : P ∈ A) (hb : P ∈ B) : P = Q :=
  Set.mem_singleton_iff.mp (hEq ▸ ⟨ha, hb⟩)

theorem disjoint_parts_of_subset_fundamentalLines {G₁ G₂ G₃ : Finset (PG 3 F)}
    (hd₁ : Disjoint (fundamentalPointSet F 3) (G₁ : Set (PG 3 F)))
    (hd₂ : Disjoint (fundamentalPointSet F 3) (G₂ : Set (PG 3 F)))
    (hsub₁ : (G₁ : Set (PG 3 F)) ⊆ fundamentalLine12 F)
    (hsub₂ : (G₂ : Set (PG 3 F)) ⊆ fundamentalLine23 F)
    (hsub₃ : (G₃ : Set (PG 3 F)) ⊆ fundamentalLine31 F) :
    Disjoint G₁ G₂ ∧ Disjoint G₂ G₃ ∧ Disjoint G₃ G₁ :=
  ⟨Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ Set.disjoint_left.mp hd₁
      (mem_fundamentalPointSet_three_iff.mpr (Or.inr (Or.inl (eq_of_inter_singleton
        fundamentalLine12_inter_fundamentalLine23 (hsub₁ h₁) (hsub₂ h₂))))) h₁,
    Finset.disjoint_left.mpr fun _ h₂ h₃ ↦ Set.disjoint_left.mp hd₂
      (mem_fundamentalPointSet_three_iff.mpr (Or.inr (Or.inr (eq_of_inter_singleton
        fundamentalLine23_inter_fundamentalLine31 (hsub₂ h₂) (hsub₃ h₃))))) h₂,
    Finset.disjoint_left.mpr fun _ h₃ h₁ ↦ Set.disjoint_left.mp hd₁
      (mem_fundamentalPointSet_three_iff.mpr (Or.inl (eq_of_inter_singleton
        fundamentalLine31_inter_fundamentalLine12 (hsub₃ h₃) (hsub₁ h₁)))) h₁⟩

private lemma not_isFundamentalLine_projectiveLine_of_parts {G₁ G₂ : Finset (PG 3 F)}
    (hd₁ : Disjoint (fundamentalPointSet F 3) (G₁ : Set (PG 3 F)))
    (hd₂ : Disjoint (fundamentalPointSet F 3) (G₂ : Set (PG 3 F)))
    (hsub₁ : (G₁ : Set (PG 3 F)) ⊆ fundamentalLine12 F)
    (hsub₂ : (G₂ : Set (PG 3 F)) ⊆ fundamentalLine23 F)
    {P₁ P₂ : PG 3 F} (hP₁ : P₁ ∈ G₁) (hP₂ : P₂ ∈ G₂) :
    ¬IsFundamentalLine F (projectiveLine P₁ P₂) := by
  rw [isFundamentalLine_iff]; rintro (h12 | h23 | h31)
  · exact Set.disjoint_left.mp hd₂ (mem_fundamentalPointSet_three_iff.mpr (Or.inr (Or.inl
      (eq_of_inter_singleton fundamentalLine12_inter_fundamentalLine23
        (h12 ▸ right_mem_projectiveLine P₁ P₂) (hsub₂ hP₂))))) hP₂
  · exact Set.disjoint_left.mp hd₁ (mem_fundamentalPointSet_three_iff.mpr (Or.inr (Or.inl
      (eq_of_inter_singleton fundamentalLine12_inter_fundamentalLine23
        (hsub₁ hP₁) (h23 ▸ left_mem_projectiveLine P₁ P₂))))) hP₁
  · exact Set.disjoint_left.mp hd₁ (mem_fundamentalPointSet_three_iff.mpr (Or.inl
      (eq_of_inter_singleton fundamentalLine31_inter_fundamentalLine12
        (h31 ▸ left_mem_projectiveLine P₁ P₂) (hsub₁ hP₁)))) hP₁

private noncomputable def coordLine (i : Fin 3) : Set (PG 3 F) :=
  ![fundamentalLine23 F, fundamentalLine31 F, fundamentalLine12 F] i
private lemma mem_coordLine_iff (i : Fin 3) {P : PG 3 F} : P ∈ coordLine i ↔ P.rep i = 0 := by
  fin_cases i <;> simp [coordLine]
private lemma isProjectiveLine_coordLine (i : Fin 3) :
    IsProjectiveLine (coordLine (F := F) i) := by
  fin_cases i <;> [exact isProjectiveLine_fundamentalLine23;
    exact isProjectiveLine_fundamentalLine31; exact isProjectiveLine_fundamentalLine12]
private lemma isFundamentalLine_coordLine (i : Fin 3) : IsFundamentalLine F (coordLine i) := by
  fin_cases i <;> [exact isFundamentalLine_fundamentalLine23;
    exact isFundamentalLine_fundamentalLine31; exact isFundamentalLine_fundamentalLine12]

private lemma mem_union_parts_iff {G G₁ G₂ G₃ : Finset (PG 3 F)}
    (hG : (G : Set (PG 3 F)) =
      fundamentalPointSet F 3 ∪ (G₁ : Set (PG 3 F)) ∪ (G₂ : Set (PG 3 F)) ∪ (G₃ : Set (PG 3 F)))
    {P : PG 3 F} :
    P ∈ G ↔ P ∈ fundamentalPointSet F 3 ∨ ∃ j : Fin 3, P ∈ (![G₂, G₃, G₁] j) := by
  rw [← Finset.mem_coe, hG]; simp only [Set.mem_union, Finset.mem_coe]; refine ⟨?_, ?_⟩
  · rintro (((hF | h1) | h2) | h3) <;>
      [exact Or.inl hF; exact Or.inr ⟨2, h1⟩; exact Or.inr ⟨0, h2⟩; exact Or.inr ⟨1, h3⟩]
  · rintro (hF | ⟨j, hj⟩)
    · exact Or.inl (Or.inl (Or.inl hF))
    · fin_cases j <;>
        [exact Or.inl (Or.inr hj); exact Or.inr hj; exact Or.inl (Or.inl (Or.inr hj))]

private lemma card_le_two_of_span_eq_univ {G G₁ G₂ G₃ : Finset (PG 3 F)}
    (hG : (G : Set (PG 3 F)) =
      fundamentalPointSet F 3 ∪ (G₁ : Set (PG 3 F)) ∪ (G₂ : Set (PG 3 F)) ∪ (G₃ : Set (PG 3 F)))
    (hs₁ : (G₁ : Set (PG 3 F)) ⊆ fundamentalLine12 F)
    (hs₂ : (G₂ : Set (PG 3 F)) ⊆ fundamentalLine23 F)
    (hs₃ : (G₃ : Set (PG 3 F)) ⊆ fundamentalLine31 F)
    (hspan : ∀ P₁ ∈ G₁, ∀ P₂ ∈ G₂, ∀ P₃ ∈ G₃,
      projectiveSpan ({P₁, P₂, P₃} : Set (PG 3 F)) = Set.univ)
    {ℓ : Set (PG 3 F)} (hℓ : IsProjectiveLine ℓ) (hnotFund : ¬IsFundamentalLine F ℓ)
    {S : Finset (PG 3 F)} (hSG : S ⊆ G) (hSℓ : (S : Set (PG 3 F)) ⊆ ℓ) : S.card ≤ 2 := by
  by_contra! hgt
  obtain ⟨A, hAS, B, hBS, C, hCS, hAB, hAC, hBC⟩ := Finset.two_lt_card.mp hgt
  let part : Fin 3 → Finset (PG 3 F) := ![G₂, G₃, G₁]
  have hps (i : Fin 3) : (part i : Set (PG 3 F)) ⊆ coordLine i := by
    fin_cases i <;> [exact hs₂; exact hs₃; exact hs₁]
  have huniq (i : Fin 3) {P Q : PG 3 F} (hP : P ∈ S) (hQ : Q ∈ S)
      (hPi : P ∈ coordLine i) (hQi : Q ∈ coordLine i) : P = Q :=
    eq_of_mem_of_isProjectiveLine hℓ (isProjectiveLine_coordLine i)
      (fun h ↦ hnotFund (h ▸ isFundamentalLine_coordLine i)) (hSℓ hP) hPi (hSℓ hQ) hQi
  have hmc {Q : PG 3 F} (hQS : Q ∈ S) : ∃ i : Fin 3, Q ∈ coordLine i := by
    rcases (mem_union_parts_iff hG).mp (hSG hQS) with (hF | ⟨j, hj⟩)
    · rcases (mem_fundamentalPointSet_iff.mp hF |> isFundamentalPoint_iff.mp) with ⟨m, rfl⟩
      exact ⟨m + 1, (mem_coordLine_iff _).mpr
        ((rep_fundamentalPoint_eq_zero_iff m (m + 1)).mpr (by fin_cases m <;> decide))⟩
    · exact ⟨j, hps j hj⟩
  have hnF {P Q R : PG 3 F} (hPS : P ∈ S) (hQS : Q ∈ S) (hRS : R ∈ S)
      (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R) : ∃ i : Fin 3, P ∈ part i :=
    ((mem_union_parts_iff hG).mp (hSG hPS)).resolve_left fun hPF ↦ by
      rcases (mem_fundamentalPointSet_iff.mp hPF |> isFundamentalPoint_iff.mp) with ⟨m, rfl⟩
      have hin {X} (hXS : X ∈ S) (hXP : X ≠ fundamentalPoint F m) : X ∈ coordLine m := by
        rcases hmc hXS with ⟨i, hi⟩
        exact if him : i = m then him ▸ hi else False.elim (hXP (huniq i hXS hPS hi
          ((mem_coordLine_iff i).mpr ((rep_fundamentalPoint_eq_zero_iff m i).mpr him))))
      exact hQR (huniq m hQS hRS (hin hQS hPQ.symm) (hin hRS hPR.symm))
  obtain ⟨i, hi⟩ := hnF hAS hBS hCS hAB hAC hBC
  obtain ⟨j, hj⟩ := hnF hBS hAS hCS hAB.symm hBC hAC
  obtain ⟨k, hk⟩ := hnF hCS hAS hBS hAC.symm hBC.symm hAB
  have hij : i ≠ j := fun h ↦ hAB (huniq i hAS hBS (hps i hi) (h ▸ hps j hj))
  have hik : i ≠ k := fun h ↦ hAC (huniq i hAS hCS (hps i hi) (h ▸ hps k hk))
  have hjk : j ≠ k := fun h ↦ hBC (huniq j hBS hCS (hps j hj) (h ▸ hps k hk))
  have hex (r : Fin 3) : ∃ P ∈ S, P ∈ part r := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases r <;> first
      | contradiction | exact ⟨A, hAS, hi⟩ | exact ⟨B, hBS, hj⟩ | exact ⟨C, hCS, hk⟩
  obtain ⟨P₁, hP₁S, hP₁⟩ := hex 2; obtain ⟨P₂, hP₂S, hP₂⟩ := hex 0
  obtain ⟨P₃, hP₃S, hP₃⟩ := hex 1
  refine isProjectiveLine_ne_univ hℓ (Set.eq_univ_of_univ_subset
    (hspan P₁ hP₁ P₂ hP₂ P₃ hP₃ ▸ projectiveSpan_subset_of_isProjectiveLine hℓ ?_))
  rintro Q (hQ | hQ | hQ) <;> subst Q <;> [exact hSℓ hP₁S; exact hSℓ hP₂S; exact hSℓ hP₃S]

theorem isBalancedQuasiArcPartition_iff_span_eq_univ {G G₁ G₂ G₃ : Finset (PG 3 F)} {x : ℕ} :
    IsBalancedQuasiArcPartition G G₁ G₂ G₃ x ↔
      (G : Set (PG 3 F)) = fundamentalPointSet F 3 ∪ (G₁ : Set (PG 3 F)) ∪
          (G₂ : Set (PG 3 F)) ∪ (G₃ : Set (PG 3 F)) ∧
      Disjoint (fundamentalPointSet F 3) (G₁ : Set (PG 3 F)) ∧
      Disjoint (fundamentalPointSet F 3) (G₂ : Set (PG 3 F)) ∧
      Disjoint (fundamentalPointSet F 3) (G₃ : Set (PG 3 F)) ∧
      G₁.card = x ∧ G₂.card = x ∧ G₃.card = x ∧ (G₁ : Set (PG 3 F)) ⊆ fundamentalLine12 F ∧
      (G₂ : Set (PG 3 F)) ⊆ fundamentalLine23 F ∧ (G₃ : Set (PG 3 F)) ⊆ fundamentalLine31 F ∧
      ∀ P₁ ∈ G₁, ∀ P₂ ∈ G₂, ∀ P₃ ∈ G₃,
        projectiveSpan ({P₁, P₂, P₃} : Set (PG 3 F)) = Set.univ := by
  classical
  rw [isBalancedQuasiArcPartition_def]
  refine ⟨fun ⟨hG, hd₁, hd₂, hd₃, hd12, hd23, hd31, hc₁, hc₂, hc₃, hs₁, hs₂, hs₃, hline⟩ ↦
      ⟨hG, hd₁, hd₂, hd₃, hc₁, hc₂, hc₃, hs₁, hs₂, hs₃, fun P₁ hP₁ P₂ hP₂ P₃ hP₃ ↦ ?_⟩,
    fun ⟨hG, hd₁, hd₂, hd₃, hc₁, hc₂, hc₃, hs₁, hs₂, hs₃, hspan⟩ ↦ ?_⟩
  · have h12 : P₁ ≠ P₂ := fun h ↦ Finset.disjoint_left.mp hd12 hP₁ (h ▸ hP₂)
    have h23 : P₂ ≠ P₃ := fun h ↦ Finset.disjoint_left.mp hd23 hP₂ (h ▸ hP₃)
    have h31 : P₃ ≠ P₁ := fun h ↦ Finset.disjoint_left.mp hd31 hP₃ (h ▸ hP₁)
    refine projectiveSpan_triple_eq_univ_of_not_mem_projectiveLine h12 fun hP₃_mem ↦ ?_
    have hle := hline (projectiveLine P₁ P₂) (isProjectiveLine_projectiveLine h12)
      (not_isFundamentalLine_projectiveLine_of_parts hd₁ hd₂ hs₁ hs₂ hP₁ hP₂) {P₁, P₂, P₃}
      (fun Q hQ ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
        rcases hQ with (hQ | hQ | hQ) <;> subst Q <;> refine (mem_union_parts_iff hG).mpr ?_ <;>
          [exact Or.inr ⟨2, hP₁⟩; exact Or.inr ⟨0, hP₂⟩; exact Or.inr ⟨1, hP₃⟩])
      (fun Q hQ ↦ by
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hQ
        rcases hQ with (hQ | hQ | hQ) <;> subst Q <;>
          [exact left_mem_projectiveLine P₁ P₂; exact right_mem_projectiveLine P₁ P₂;
            exact hP₃_mem])
    rw [Finset.card_insert_of_notMem (by simp [h12, h31.symm]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton] at hle; omega
  · obtain ⟨hd12, hd23, hd31⟩ := disjoint_parts_of_subset_fundamentalLines hd₁ hd₂ hs₁ hs₂ hs₃
    exact ⟨hG, hd₁, hd₂, hd₃, hd12, hd23, hd31, hc₁, hc₂, hc₃, hs₁, hs₂, hs₃,
      fun _ hℓ hnf _ hSG hSℓ ↦ card_le_two_of_span_eq_univ hG hs₁ hs₂ hs₃ hspan hℓ hnf hSG hSℓ⟩

theorem isGeneralBalancedQuasiArcWith_iff_span_eq_univ
    {E₁ E₂ E₃ : PG 3 F} {G : Finset (PG 3 F)} {x : ℕ} :
    IsGeneralBalancedQuasiArcWith E₁ E₂ E₃ G x ↔
      projectiveSpan ({E₁, E₂, E₃} : Set (PG 3 F)) = Set.univ ∧
      ∃ G₁ G₂ G₃ : Finset (PG 3 F),
        (G : Set (PG 3 F)) = ({E₁, E₂, E₃} : Set (PG 3 F)) ∪ (G₁ : Set (PG 3 F)) ∪
            (G₂ : Set (PG 3 F)) ∪ (G₃ : Set (PG 3 F)) ∧
        Disjoint ({E₁, E₂, E₃} : Set (PG 3 F)) (G₁ : Set (PG 3 F)) ∧
        Disjoint ({E₁, E₂, E₃} : Set (PG 3 F)) (G₂ : Set (PG 3 F)) ∧
        Disjoint ({E₁, E₂, E₃} : Set (PG 3 F)) (G₃ : Set (PG 3 F)) ∧
        G₁.card = x ∧ G₂.card = x ∧ G₃.card = x ∧
        (G₁ : Set (PG 3 F)) ⊆ projectiveLine E₁ E₂ ∧ (G₂ : Set (PG 3 F)) ⊆ projectiveLine E₂ E₃ ∧
        (G₃ : Set (PG 3 F)) ⊆ projectiveLine E₃ E₁ ∧
        ∀ P₁ ∈ G₁, ∀ P₂ ∈ G₂, ∀ P₃ ∈ G₃,
          projectiveSpan ({P₁, P₂, P₃} : Set (PG 3 F)) = Set.univ := by
  let gsp (A B C : PG 3 F) (H : Finset (PG 3 F)) : Prop := ∃ G₁ G₂ G₃ : Finset (PG 3 F),
    generalPart A B C H G₁ G₂ G₃ x
      (∀ P₁ ∈ G₁, ∀ P₂ ∈ G₂, ∀ P₃ ∈ G₃, projectiveSpan ({P₁, P₂, P₃} : Set (PG 3 F)) = Set.univ)
  have hgmap (e : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) {A B C} {H : Finset (PG 3 F)} (h : gsp A B C H) :
      gsp (pgEquiv e A) (pgEquiv e B) (pgEquiv e C) (H.map (pgEquiv e).toEmbedding) := by
    rcases h with ⟨G₁, G₂, G₃, hp⟩
    refine ⟨G₁.map _, G₂.map _, G₃.map _, generalPart_map e (fun hsp _ h₁ _ h₂ _ h₃ ↦ ?_) hp⟩
    rcases Finset.mem_map.mp h₁ with ⟨Q₁, hQ₁, rfl⟩
    rcases Finset.mem_map.mp h₂ with ⟨Q₂, hQ₂, rfl⟩
    rcases Finset.mem_map.mp h₃ with ⟨Q₃, hQ₃, rfl⟩
    exact span_triple_pgEquiv e (hsp Q₁ hQ₁ Q₂ hQ₂ Q₃ hQ₃)
  change IsGeneralBalancedQuasiArcWith E₁ E₂ E₃ G x ↔
    projectiveSpan ({E₁, E₂, E₃} : Set (PG 3 F)) = Set.univ ∧ gsp E₁ E₂ E₃ G
  by_cases hE : projectiveSpan ({E₁, E₂, E₃} : Set (PG 3 F)) = Set.univ
  · have hbase (H : Finset (PG 3 F)) : IsBalancedQuasiArc H x ↔
        gsp (fundamentalPoint F 0) (fundamentalPoint F 1) (fundamentalPoint F 2) H := by
      rw [isBalancedQuasiArc_def]
      refine exists_congr fun G₁ ↦ exists_congr fun G₂ ↦ exists_congr fun G₃ ↦ ?_
      rw [isBalancedQuasiArcPartition_iff_span_eq_univ, ← triple_fundamentalPoint_eq_set,
        fundamentalLine12_def, fundamentalLine23_def, fundamentalLine31_def]; rfl
    rw [isGeneralBalancedQuasiArcWith_iff_map hE, show (⟨Projectivization.map
      (frameLinearEquiv hE).toLinearMap (frameLinearEquiv hE).injective,
      Projectivization.map_injective _ _⟩ : PG 3 F ↪ PG 3 F) =
      (pgEquiv (frameLinearEquiv hE)).toEmbedding from rfl, hbase, and_iff_right hE,
      ← projectivizationMap_frameLinearEquiv_first hE,
      ← projectivizationMap_frameLinearEquiv_second hE,
      ← projectivizationMap_frameLinearEquiv_third hE, ← coe_pgEquiv]
    exact ⟨fun h ↦ by
      simpa only [coe_pgEquiv, map_symm_map_eq (frameLinearEquiv hE),
        map_symm_map_finset (frameLinearEquiv hE) G] using hgmap (frameLinearEquiv hE).symm h,
      hgmap (frameLinearEquiv hE)⟩
  · rw [isGeneralBalancedQuasiArcWith_def]; simp [hE]

theorem forall_subset_card_le_two_iff_card_filter_le_two
    {G : Finset (PG 3 F)} {ℓ : Set (PG 3 F)} [DecidablePred (· ∈ ℓ)] :
    (∀ S : Finset (PG 3 F), S ⊆ G → (S : Set (PG 3 F)) ⊆ ℓ → S.card ≤ 2) ↔
      (G.filter (· ∈ ℓ)).card ≤ 2 :=
  ⟨fun h ↦ h (G.filter (· ∈ ℓ)) (Finset.filter_subset _ _) fun _ hP ↦ (Finset.mem_filter.mp hP).2,
    fun h _ hSG hSℓ ↦
      (Finset.card_le_card fun _ hP ↦ Finset.mem_filter.mpr ⟨hSG hP, hSℓ hP⟩).trans h⟩

theorem IsBalancedQuasiArc.card_filter_le_two {G : Finset (PG 3 F)} {x : ℕ}
    (h : IsBalancedQuasiArc G x) {ℓ : Set (PG 3 F)} [DecidablePred (· ∈ ℓ)]
    (hℓ : IsProjectiveLine ℓ) (hnotFund : ¬IsFundamentalLine F ℓ) :
    (G.filter (· ∈ ℓ)).card ≤ 2 :=
  let ⟨_, _, _, hp⟩ := (isBalancedQuasiArc_def G x).mp h
  forall_subset_card_le_two_iff_card_filter_le_two.mp
    (((isBalancedQuasiArcPartition_def _ _ _ _ _).mp hp).2.2.2.2.2.2.2.2.2.2.2.2.2 ℓ hℓ hnotFund)

theorem isBalancedQuasiArcPartition_fundamentalPointFinset :
    IsBalancedQuasiArcPartition (fundamentalPointFinset F 3) ∅ ∅ ∅ 0 := by
  rw [isBalancedQuasiArcPartition_iff_span_eq_univ]; simp
theorem isBalancedQuasiArc_fundamentalPointFinset :
    IsBalancedQuasiArc (fundamentalPointFinset F 3) 0 :=
  (isBalancedQuasiArc_def _ _).mpr ⟨∅, ∅, ∅, isBalancedQuasiArcPartition_fundamentalPointFinset⟩

@[simp] theorem isBalancedQuasiArc_zero_iff {G : Finset (PG 3 F)} :
    IsBalancedQuasiArc G 0 ↔ G = fundamentalPointFinset F 3 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ isBalancedQuasiArc_fundamentalPointFinset⟩
  rcases (isBalancedQuasiArc_def G 0).mp h with ⟨G₁, G₂, G₃, hp⟩
  rcases (isBalancedQuasiArcPartition_def G G₁ G₂ G₃ 0).mp hp with
    ⟨hG, _, _, _, _, _, _, hc₁, hc₂, hc₃, _, _, _, _⟩
  rw [Finset.card_eq_zero] at hc₁ hc₂ hc₃; subst hc₁; subst hc₂; subst hc₃
  rw [← Finset.coe_inj, coe_fundamentalPointFinset, hG]; simp

theorem isGeneralBalancedQuasiArcWith_zero_iff {E₁ E₂ E₃ : PG 3 F} {G : Finset (PG 3 F)} :
    IsGeneralBalancedQuasiArcWith E₁ E₂ E₃ G 0 ↔
      projectiveSpan ({E₁, E₂, E₃} : Set (PG 3 F)) = Set.univ ∧
        (G : Set (PG 3 F)) = {E₁, E₂, E₃} := by
  rw [isGeneralBalancedQuasiArcWith_iff_span_eq_univ]
  refine and_congr_right fun _ ↦ ⟨?_, fun hG ↦ ⟨∅, ∅, ∅, by simp [hG]⟩⟩
  rintro ⟨G₁, G₂, G₃, hG, _, _, _, hc₁, hc₂, hc₃, _, _, _, _⟩
  rw [Finset.card_eq_zero] at hc₁ hc₂ hc₃; subst hc₁; subst hc₂; subst hc₃; simpa using hG

theorem IsBalancedQuasiArcPartition.hasFullProjectiveRankSet
    {G G₁ G₂ G₃ : Finset (PG 3 F)} {x : ℕ}
    (h : IsBalancedQuasiArcPartition G G₁ G₂ G₃ x) : HasFullProjectiveRankSet G :=
  (hasFullProjectiveRankSet_def G).mpr <| Set.eq_univ_of_univ_subset <|
    (fundamentalPointSet_def F 3 ▸ projectiveSpan_range_fundamentalPoint) ▸
      projectiveSpan_mono fun _ hP ↦
        ((isBalancedQuasiArcPartition_def _ _ _ _ _).mp h).1.symm ▸ Or.inl (Or.inl (Or.inl hP))
theorem IsBalancedQuasiArc.hasFullProjectiveRankSet {G : Finset (PG 3 F)} {x : ℕ}
    (h : IsBalancedQuasiArc G x) : HasFullProjectiveRankSet G :=
  let ⟨_, _, _, hp⟩ := (isBalancedQuasiArc_def G x).mp h; hp.hasFullProjectiveRankSet

theorem IsBalancedQuasiArcPartition.eq_union {G G₁ G₂ G₃ : Finset (PG 3 F)} {x : ℕ}
    (h : IsBalancedQuasiArcPartition G G₁ G₂ G₃ x) [DecidableEq (PG 3 F)] :
    G = fundamentalPointFinset F 3 ∪ G₁ ∪ G₂ ∪ G₃ := by
  rw [← Finset.coe_inj]; push_cast; rw [coe_fundamentalPointFinset]
  exact ((isBalancedQuasiArcPartition_def _ _ _ _ _).mp h).1

theorem IsBalancedQuasiArcPartition.card_eq {G G₁ G₂ G₃ : Finset (PG 3 F)} {x : ℕ}
    (h : IsBalancedQuasiArcPartition G G₁ G₂ G₃ x) : G.card = 3 * x + 3 := by
  classical
  rcases (isBalancedQuasiArcPartition_def _ _ _ _ _).mp h with
    ⟨_, hd₁, hd₂, hd₃, hd12, hd23, hd31, hc₁, hc₂, hc₃, _, _, _, _⟩
  have hdf {H : Finset (PG 3 F)} (hd : Disjoint (fundamentalPointSet F 3) (H : Set (PG 3 F))) :
      Disjoint (fundamentalPointFinset F 3) H :=
    Finset.disjoint_coe.mp (coe_fundamentalPointFinset (F := F) 3 ▸ hd)
  rw [h.eq_union, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨hdf hd₃, hd31.symm⟩, hd23⟩),
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdf hd₂, hd12⟩),
    Finset.card_union_of_disjoint (hdf hd₁), card_fundamentalPointFinset, hc₁, hc₂, hc₃]; omega
theorem IsBalancedQuasiArc.card_eq {G : Finset (PG 3 F)} {x : ℕ} (h : IsBalancedQuasiArc G x) :
    G.card = 3 * x + 3 :=
  let ⟨_, _, _, hp⟩ := (isBalancedQuasiArc_def G x).mp h; hp.card_eq
theorem IsGeneralBalancedQuasiArcWith.card_eq {E₁ E₂ E₃ : PG 3 F} {G : Finset (PG 3 F)} {x : ℕ}
    (h : IsGeneralBalancedQuasiArcWith E₁ E₂ E₃ G x) : G.card = 3 * x + 3 := by
  have hE := ((isGeneralBalancedQuasiArcWith_def E₁ E₂ E₃ G x).mp h).1
  simpa using ((isGeneralBalancedQuasiArcWith_iff_map hE G x).mp h).card_eq

private lemma card_filter_coordLine {G G₁ G₂ G₃ : Finset (PG 3 F)} {x : ℕ}
    (h : IsBalancedQuasiArcPartition G G₁ G₂ G₃ x) (i : Fin 3)
    [DecidablePred (· ∈ coordLine (F := F) i)] : (G.filter (· ∈ coordLine i)).card = x + 2 := by
  classical
  rcases (isBalancedQuasiArcPartition_def _ _ _ _ _).mp h with
    ⟨hG, hd₁, hd₂, hd₃, _, _, _, hc₁, hc₂, hc₃, hs₁, hs₂, hs₃, _⟩
  let part : Fin 3 → Finset (PG 3 F) := ![G₂, G₃, G₁]
  have hps (j : Fin 3) : (part j : Set (PG 3 F)) ⊆ coordLine j := by
    fin_cases j <;> [exact hs₂; exact hs₃; exact hs₁]
  have hpd (j : Fin 3) : Disjoint (fundamentalPointSet F 3) (part j : Set (PG 3 F)) := by
    fin_cases j <;> [exact hd₂; exact hd₃; exact hd₁]
  have hfilter : G.filter (· ∈ coordLine i) =
      {fundamentalPoint F (i + 1), fundamentalPoint F (i + 2)} ∪ part i := by
    ext P; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, mem_coordLine_iff]
    refine ⟨fun ⟨hPG, hPi⟩ ↦ ?_, ?_⟩
    · rcases (mem_union_parts_iff hG).mp hPG with (hPF | ⟨j, hPj⟩)
      · rcases (mem_fundamentalPointSet_iff.mp hPF |> isFundamentalPoint_iff.mp) with ⟨m, rfl⟩
        fin_cases i <;> fin_cases m <;> simp_all
      · refine if hji : j = i then Or.inr (hji ▸ hPj) else False.elim
          (Set.disjoint_left.mp (hpd j) ?_ hPj)
        have := (mem_coordLine_iff j).mp (hps j hPj)
        rw [mem_fundamentalPointSet_three_iff, eq_fundamentalPoint_zero_iff,
          eq_fundamentalPoint_one_iff, eq_fundamentalPoint_two_iff]
        fin_cases i <;> fin_cases j <;> simp_all
    · have hf (m : Fin 3) (hm : i ≠ m) : fundamentalPoint F m ∈ G ∧
          (fundamentalPoint F m).rep i = 0 :=
        ⟨(mem_union_parts_iff hG).mpr (Or.inl (mem_fundamentalPointSet_iff.mpr
          (isFundamentalPoint_fundamentalPoint _))), (rep_fundamentalPoint_eq_zero_iff _ _).mpr hm⟩
      rintro ((rfl | rfl) | hPi)
      · exact hf _ (by fin_cases i <;> decide)
      · exact hf _ (by fin_cases i <;> decide)
      · exact ⟨(mem_union_parts_iff hG).mpr (Or.inr ⟨i, hPi⟩),
          (mem_coordLine_iff i).mp (hps i hPi)⟩
  have hcard : (part i).card = x := by fin_cases i <;> [exact hc₂; exact hc₃; exact hc₁]
  rw [hfilter, Finset.card_union_of_disjoint,
    Finset.card_pair (fundamentalPoint_injective.ne (by fin_cases i <;> decide)), hcard, add_comm]
  refine Finset.disjoint_left.mpr fun P hP hPi ↦ Set.disjoint_left.mp (hpd i) ?_ hPi
  rcases Finset.mem_insert.mp hP with (rfl | hP')
  · exact mem_fundamentalPointSet_iff.mpr (isFundamentalPoint_fundamentalPoint _)
  · exact Finset.mem_singleton.mp hP' ▸
      mem_fundamentalPointSet_iff.mpr (isFundamentalPoint_fundamentalPoint _)

theorem IsBalancedQuasiArcPartition.card_filter_fundamentalLine12 {G G₁ G₂ G₃ : Finset (PG 3 F)}
    {x : ℕ} (h : IsBalancedQuasiArcPartition G G₁ G₂ G₃ x)
    [DecidablePred (· ∈ fundamentalLine12 F)] :
    (G.filter (· ∈ fundamentalLine12 F)).card = x + 2 := by
  classical simpa [coordLine] using card_filter_coordLine h 2
theorem IsBalancedQuasiArcPartition.card_filter_fundamentalLine23 {G G₁ G₂ G₃ : Finset (PG 3 F)}
    {x : ℕ} (h : IsBalancedQuasiArcPartition G G₁ G₂ G₃ x)
    [DecidablePred (· ∈ fundamentalLine23 F)] :
    (G.filter (· ∈ fundamentalLine23 F)).card = x + 2 := by
  classical simpa [coordLine] using card_filter_coordLine h 0
theorem IsBalancedQuasiArcPartition.card_filter_fundamentalLine31 {G G₁ G₂ G₃ : Finset (PG 3 F)}
    {x : ℕ} (h : IsBalancedQuasiArcPartition G G₁ G₂ G₃ x)
    [DecidablePred (· ∈ fundamentalLine31 F)] :
    (G.filter (· ∈ fundamentalLine31 F)).card = x + 2 := by
  classical simpa [coordLine] using card_filter_coordLine h 1
theorem IsBalancedQuasiArc.card_filter_fundamentalLine12 {G : Finset (PG 3 F)} {x : ℕ}
    (h : IsBalancedQuasiArc G x) [DecidablePred (· ∈ fundamentalLine12 F)] :
    (G.filter (· ∈ fundamentalLine12 F)).card = x + 2 :=
  let ⟨_, _, _, hp⟩ := (isBalancedQuasiArc_def G x).mp h; hp.card_filter_fundamentalLine12
theorem IsBalancedQuasiArc.card_filter_fundamentalLine23 {G : Finset (PG 3 F)} {x : ℕ}
    (h : IsBalancedQuasiArc G x) [DecidablePred (· ∈ fundamentalLine23 F)] :
    (G.filter (· ∈ fundamentalLine23 F)).card = x + 2 :=
  let ⟨_, _, _, hp⟩ := (isBalancedQuasiArc_def G x).mp h; hp.card_filter_fundamentalLine23
theorem IsBalancedQuasiArc.card_filter_fundamentalLine31 {G : Finset (PG 3 F)} {x : ℕ}
    (h : IsBalancedQuasiArc G x) [DecidablePred (· ∈ fundamentalLine31 F)] :
    (G.filter (· ∈ fundamentalLine31 F)).card = x + 2 :=
  let ⟨_, _, _, hp⟩ := (isBalancedQuasiArc_def G x).mp h; hp.card_filter_fundamentalLine31

theorem IsBalancedQuasiArc.mem_fundamentalPointSet_iff_exists_secantLines
    {G : Finset (PG 3 F)} {x : ℕ} (h : IsBalancedQuasiArc G x) {P : PG 3 F} (hPG : P ∈ G) :
    P ∈ fundamentalPointSet F 3 ↔ ∃ ℓ₁ ℓ₂ : Set (PG 3 F),
      IsProjectiveLine ℓ₁ ∧ IsProjectiveLine ℓ₂ ∧ ℓ₁ ≠ ℓ₂ ∧ P ∈ ℓ₁ ∧ P ∈ ℓ₂ ∧
      (∃ S₁ ⊆ G, (S₁ : Set (PG 3 F)) ⊆ ℓ₁ ∧ S₁.card = x + 2) ∧
      (∃ S₂ ⊆ G, (S₂ : Set (PG 3 F)) ⊆ ℓ₂ ∧ S₂.card = x + 2) := by
  classical
  refine ⟨fun hPF ↦ ?_, fun ⟨ℓ₁, ℓ₂, hℓ₁, hℓ₂, hne, hP₁, hP₂, ⟨S₁, hS₁G, hS₁ℓ, hc₁⟩,
      ⟨S₂, hS₂G, hS₂ℓ, hc₂⟩⟩ ↦ ?_⟩
  · rcases (isBalancedQuasiArc_def G x).mp h with ⟨_, _, _, hp⟩
    rcases (mem_fundamentalPointSet_iff.mp hPF |> isFundamentalPoint_iff.mp) with ⟨m, rfl⟩
    have hsec (j : Fin 3) : ∃ S ⊆ G, (S : Set (PG 3 F)) ⊆ coordLine j ∧ S.card = x + 2 :=
      ⟨G.filter (· ∈ coordLine j), Finset.filter_subset _ _,
        fun _ hQ ↦ (Finset.mem_filter.mp hQ).2, card_filter_coordLine hp j⟩
    refine ⟨coordLine (m + 1), coordLine (m + 2), isProjectiveLine_coordLine _,
      isProjectiveLine_coordLine _, fun hEq ↦ ?_,
      (mem_coordLine_iff _).mpr ((rep_fundamentalPoint_eq_zero_iff _ _).mpr
        (by fin_cases m <;> decide)),
      (mem_coordLine_iff _).mpr ((rep_fundamentalPoint_eq_zero_iff _ _).mpr
        (by fin_cases m <;> decide)), hsec _, hsec _⟩
    have hm : fundamentalPoint F (m + 1) ∈ coordLine (m + 1) := hEq.symm ▸
      (mem_coordLine_iff _).mpr ((rep_fundamentalPoint_eq_zero_iff _ _).mpr
        (by fin_cases m <;> decide))
    exact ((rep_fundamentalPoint_eq_zero_iff _ _).mp ((mem_coordLine_iff _).mp hm)) rfl
  · refine if hx0 : x = 0 then by
      subst hx0
      rwa [isBalancedQuasiArc_zero_iff.mp h, ← Finset.mem_coe, coe_fundamentalPointFinset] at hPG
    else ?_
    have hfund {L : Set (PG 3 F)} {S : Finset (PG 3 F)} (hL : IsProjectiveLine L)
        (hSG : S ⊆ G) (hSL : (S : Set (PG 3 F)) ⊆ L) (hc : S.card = x + 2) :
        ∃ i : Fin 3, L = coordLine i := by
      have hf : IsFundamentalLine F L := by
        by_contra hnot
        have := (Finset.card_le_card fun _ hQ ↦
          Finset.mem_filter.mpr ⟨hSG hQ, hSL hQ⟩).trans (h.card_filter_le_two hL hnot); omega
      rcases isFundamentalLine_iff.mp hf with (rfl | rfl | rfl) <;>
        [exact ⟨2, rfl⟩; exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
    rcases hfund hℓ₁ hS₁G hS₁ℓ hc₁ with ⟨i, rfl⟩; rcases hfund hℓ₂ hS₂G hS₂ℓ hc₂ with ⟨j, rfl⟩
    have hij : i ≠ j := fun hEq ↦ hne (hEq ▸ rfl)
    rw [mem_coordLine_iff] at hP₁ hP₂; rw [mem_fundamentalPointSet_three_iff,
      eq_fundamentalPoint_zero_iff, eq_fundamentalPoint_one_iff, eq_fundamentalPoint_two_iff]
    fin_cases i <;> fin_cases j <;> simp_all

private lemma rep_ne_zero_of_notMem_fund {P : PG 3 F} (hnotF : P ∉ fundamentalPointSet F 3)
    {i j : Fin 3} (hij : i ≠ j) (hi0 : P.rep i = 0) : P.rep j ≠ 0 := fun hj0 ↦ hnotF (by
  rw [mem_fundamentalPointSet_three_iff, eq_fundamentalPoint_zero_iff,
    eq_fundamentalPoint_one_iff, eq_fundamentalPoint_two_iff]
  fin_cases i <;> fin_cases j <;> simp_all)

theorem eq_triangleSidePoint1_of_mem_fundamentalLine23
    {P : PG 3 F} (hP : P ∈ fundamentalLine23 F) (hnotF : P ∉ fundamentalPointSet F 3) :
    P = triangleSidePoint1 (-(P.rep 2 / P.rep 1)) ∧ -(P.rep 2 / P.rep 1) ≠ 0 := by
  have h0 := mem_fundamentalLine23_iff.mp hP
  have h1 := rep_ne_zero_of_notMem_fund hnotF (by decide : (0 : Fin 3) ≠ 1) h0
  refine ⟨?_, neg_ne_zero.mpr (div_ne_zero
    (rep_ne_zero_of_notMem_fund hnotF (by decide : (0 : Fin 3) ≠ 2) h0) h1)⟩
  conv_lhs => rw [← P.mk_rep]
  rw [triangleSidePoint1_def, Projectivization.mk_eq_mk_iff]
  exact ⟨Units.mk0 (P.rep 1) h1, by ext i; fin_cases i <;> simp [h0, mul_div_cancel₀ _ h1]⟩
theorem eq_triangleSidePoint2_of_mem_fundamentalLine31
    {P : PG 3 F} (hP : P ∈ fundamentalLine31 F) (hnotF : P ∉ fundamentalPointSet F 3) :
    P = triangleSidePoint2 (-(P.rep 0 / P.rep 2)) ∧ -(P.rep 0 / P.rep 2) ≠ 0 := by
  have h1 := mem_fundamentalLine31_iff.mp hP
  have h2 := rep_ne_zero_of_notMem_fund hnotF (by decide : (1 : Fin 3) ≠ 2) h1
  refine ⟨?_, neg_ne_zero.mpr (div_ne_zero
    (rep_ne_zero_of_notMem_fund hnotF (by decide : (1 : Fin 3) ≠ 0) h1) h2)⟩
  conv_lhs => rw [← P.mk_rep]
  rw [triangleSidePoint2_def, Projectivization.mk_eq_mk_iff]
  exact ⟨Units.mk0 (P.rep 2) h2, by ext i; fin_cases i <;> simp [h1, mul_div_cancel₀ _ h2]⟩
theorem eq_triangleSidePoint3_of_mem_fundamentalLine12
    {P : PG 3 F} (hP : P ∈ fundamentalLine12 F) (hnotF : P ∉ fundamentalPointSet F 3) :
    P = triangleSidePoint3 (-(P.rep 1 / P.rep 0)) ∧ -(P.rep 1 / P.rep 0) ≠ 0 := by
  have h2 := mem_fundamentalLine12_iff.mp hP
  have h0 := rep_ne_zero_of_notMem_fund hnotF (by decide : (2 : Fin 3) ≠ 0) h2
  refine ⟨?_, neg_ne_zero.mpr (div_ne_zero
    (rep_ne_zero_of_notMem_fund hnotF (by decide : (2 : Fin 3) ≠ 1) h2) h0)⟩
  conv_lhs => rw [← P.mk_rep]
  rw [triangleSidePoint3_def, Projectivization.mk_eq_mk_iff]
  exact ⟨Units.mk0 (P.rep 0) h0, by ext i; fin_cases i <;> simp [h2, mul_div_cancel₀ _ h0]⟩

theorem mul_ne_one_of_projectiveSpan_triangleSidePoints_eq_univ {s₁ s₂ s₃ : F}
    (h : projectiveSpan
      ({triangleSidePoint3 s₃, triangleSidePoint1 s₁, triangleSidePoint2 s₂} : Set (PG 3 F)) =
      Set.univ) : s₁ * s₂ * s₃ ≠ 1 := fun h1 ↦ by
  have hmem : triangleSidePoint3 s₃ ∈
      projectiveLine (triangleSidePoint1 s₁) (triangleSidePoint2 s₂) := by
    rw [mem_projectiveLine_iff, submodule_triangleSidePoint3, submodule_triangleSidePoint1,
      submodule_triangleSidePoint2, Submodule.span_singleton_le_iff_mem]
    have hv : (![1, -s₃, 0] : Fin 3 → F) =
        (-s₃) • ![0, 1, -s₁] + (-(s₁ * s₃)) • ![-s₂, 0, 1] := by
      ext i; fin_cases i <;> [simp [← h1]; simp; simp] <;> ring
    exact hv ▸ Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
      (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
  have hne : triangleSidePoint1 s₁ ≠ triangleSidePoint2 s₂ := fun hEq ↦ by
    rw [triangleSidePoint1_def, triangleSidePoint2_def, Projectivization.mk_eq_mk_iff'] at hEq
    rcases hEq with ⟨c, hc⟩; simpa using congr_fun hc 1
  refine isProjectiveLine_ne_univ (isProjectiveLine_projectiveLine hne)
    (Set.eq_univ_of_univ_subset (h ▸ projectiveSpan_subset_of_isProjectiveLine
      (isProjectiveLine_projectiveLine hne) ?_))
  rintro Q (hQ | hQ | hQ) <;> subst Q <;>
    [exact hmem; exact left_mem_projectiveLine _ _; exact right_mem_projectiveLine _ _]

theorem IsBalancedQuasiArcPartition.two_mul_add_one_le_card [Fintype F]
    {G G₁ G₂ G₃ : Finset (PG 3 F)} {x : ℕ}
    (h : IsBalancedQuasiArcPartition G G₁ G₂ G₃ x) (hx : 0 < x) :
    2 * x + 1 ≤ Fintype.card F := by
  classical
  rcases isBalancedQuasiArcPartition_iff_span_eq_univ.mp h with
    ⟨_, hd₁, hd₂, hd₃, hc₁, hc₂, hc₃, hs₁, hs₂, hs₃, hspan⟩
  obtain ⟨P₁, hP₁⟩ := Finset.card_pos.mp (hc₁.symm ▸ hx)
  obtain ⟨hP₁_eq, hs₃_ne⟩ :=
    eq_triangleSidePoint3_of_mem_fundamentalLine12 (hs₁ hP₁) (Set.disjoint_right.mp hd₁ hP₁)
  have hG₂ {Q} (hQ : Q ∈ G₂) :=
    eq_triangleSidePoint1_of_mem_fundamentalLine23 (hs₂ hQ) (Set.disjoint_right.mp hd₂ hQ)
  have hG₃ {R} (hR : R ∈ G₃) :=
    eq_triangleSidePoint2_of_mem_fundamentalLine31 (hs₃ hR) (Set.disjoint_right.mp hd₃ hR)
  let s₃ : F := -(P₁.rep 1 / P₁.rep 0)
  let f₂ : PG 3 F → F := fun Q ↦ -(Q.rep 2 / Q.rep 1)
  let f₃ : PG 3 F → F := fun R ↦ (-(R.rep 0 / R.rep 2) * s₃)⁻¹
  have hf₂ : Set.InjOn f₂ (G₂ : Set (PG 3 F)) := fun _ h₁ _ h₂ hEq ↦
    (hG₂ h₁).1.trans ((congr_arg triangleSidePoint1 hEq).trans (hG₂ h₂).1.symm)
  have hf₃ : Set.InjOn f₃ (G₃ : Set (PG 3 F)) := fun _ h₁ _ h₂ hEq ↦
    (hG₃ h₁).1.trans ((congr_arg triangleSidePoint2
      (mul_right_cancel₀ hs₃_ne (inv_injective hEq))).trans (hG₃ h₂).1.symm)
  have hdisj : Disjoint (G₂.image f₂) (G₃.image f₃) := Finset.disjoint_left.mpr fun _ ha₂ ha₃ ↦ by
    rcases Finset.mem_image.mp ha₂ with ⟨Q, hQ, rfl⟩
    rcases Finset.mem_image.mp ha₃ with ⟨R, hR, hEq⟩
    have hsp := hspan P₁ hP₁ Q hQ R hR; rw [hP₁_eq, (hG₂ hQ).1, (hG₃ hR).1] at hsp
    refine mul_ne_one_of_projectiveSpan_triangleSidePoints_eq_univ hsp ?_
    change (-(R.rep 0 / R.rep 2) * s₃)⁻¹ = -(Q.rep 2 / Q.rep 1) at hEq
    rw [← hEq, mul_assoc, inv_mul_cancel₀ (mul_ne_zero (hG₃ hR).2 hs₃_ne)]
  have hsub : G₂.image f₂ ∪ G₃.image f₃ ⊆ Finset.univ.erase (0 : F) := fun a ha ↦ by
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ a⟩
    rcases Finset.mem_union.mp ha with (ha₂ | ha₃)
    · rcases Finset.mem_image.mp ha₂ with ⟨Q, hQ, rfl⟩; exact (hG₂ hQ).2
    · rcases Finset.mem_image.mp ha₃ with ⟨R, hR, rfl⟩
      exact inv_ne_zero (mul_ne_zero (hG₃ hR).2 hs₃_ne)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hf₂,
    Finset.card_image_of_injOn hf₃, hc₂, hc₃,
    Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ] at hle
  have := Fintype.card_pos_iff.mpr ⟨(0 : F)⟩; omega

theorem IsBalancedQuasiArc.two_mul_add_one_le_card [Fintype F]
    {G : Finset (PG 3 F)} {x : ℕ} (h : IsBalancedQuasiArc G x) (hx : 0 < x) :
    2 * x + 1 ≤ Fintype.card F :=
  let ⟨_, _, _, hp⟩ := (isBalancedQuasiArc_def G x).mp h; hp.two_mul_add_one_le_card hx
theorem IsBalancedQuasiArcPartition.le_card_sub_one_div_two [Fintype F]
    {G G₁ G₂ G₃ : Finset (PG 3 F)} {x : ℕ}
    (h : IsBalancedQuasiArcPartition G G₁ G₂ G₃ x) (hx : 0 < x) :
    x ≤ (Fintype.card F - 1) / 2 := by have := h.two_mul_add_one_le_card hx; omega
theorem IsBalancedQuasiArc.le_card_sub_one_div_two [Fintype F]
    {G : Finset (PG 3 F)} {x : ℕ} (h : IsBalancedQuasiArc G x) (hx : 0 < x) :
    x ≤ (Fintype.card F - 1) / 2 := by have := h.two_mul_add_one_le_card hx; omega
theorem IsGeneralBalancedQuasiArcWith.le_card_sub_one_div_two [Fintype F]
    {E₁ E₂ E₃ : PG 3 F} {G : Finset (PG 3 F)} {x : ℕ}
    (h : IsGeneralBalancedQuasiArcWith E₁ E₂ E₃ G x) (hx : 0 < x) :
    x ≤ (Fintype.card F - 1) / 2 :=
  ((isGeneralBalancedQuasiArcWith_iff_map
    (((isGeneralBalancedQuasiArcWith_def E₁ E₂ E₃ G x).mp h).1) G x).mp h).le_card_sub_one_div_two
    hx

theorem IsBalancedQuasiArc.eq_zero_of_card_eq_two [Fintype F]
    (hq : Fintype.card F = 2) {G : Finset (PG 3 F)} {x : ℕ} (h : IsBalancedQuasiArc G x) :
    x = 0 ∧ G = fundamentalPointFinset F 3 := by
  have hx0 : x = 0 := by
    by_contra hx; have := h.two_mul_add_one_le_card (Nat.pos_of_ne_zero hx); omega
  subst hx0; exact ⟨rfl, isBalancedQuasiArc_zero_iff.mp h⟩
theorem IsGeneralBalancedQuasiArcWith.eq_zero_of_card_eq_two [Fintype F]
    (hq : Fintype.card F = 2) {E₁ E₂ E₃ : PG 3 F} {G : Finset (PG 3 F)} {x : ℕ}
    (h : IsGeneralBalancedQuasiArcWith E₁ E₂ E₃ G x) :
    x = 0 ∧ (G : Set (PG 3 F)) = {E₁, E₂, E₃} := by
  have hE := ((isGeneralBalancedQuasiArcWith_def E₁ E₂ E₃ G x).mp h).1
  have hx0 := (((isGeneralBalancedQuasiArcWith_iff_map hE G x).mp h).eq_zero_of_card_eq_two hq).1
  subst hx0; exact ⟨rfl, (isGeneralBalancedQuasiArcWith_zero_iff.mp h).2⟩

theorem IsBalancedQuasiArcPartition.exists_subset_of_le {G G₁ G₂ G₃ : Finset (PG 3 F)} {w x : ℕ}
    (h : IsBalancedQuasiArcPartition G G₁ G₂ G₃ w) (hx : x ≤ w) :
    ∃ G' G₁' G₂' G₃' : Finset (PG 3 F),
      G' ⊆ G ∧ IsBalancedQuasiArcPartition G' G₁' G₂' G₃' x := by
  classical
  rcases isBalancedQuasiArcPartition_iff_span_eq_univ.mp h with
    ⟨hG, hd₁, hd₂, hd₃, hc₁, hc₂, hc₃, hsub₁, hsub₂, hsub₃, hspan⟩
  obtain ⟨G₁', hG₁'s, hG₁'c⟩ := Finset.exists_subset_card_eq (hc₁ ▸ hx)
  obtain ⟨G₂', hG₂'s, hG₂'c⟩ := Finset.exists_subset_card_eq (hc₂ ▸ hx)
  obtain ⟨G₃', hG₃'s, hG₃'c⟩ := Finset.exists_subset_card_eq (hc₃ ▸ hx)
  refine ⟨fundamentalPointFinset F 3 ∪ G₁' ∪ G₂' ∪ G₃', G₁', G₂', G₃', fun P hP ↦ ?_, ?_⟩
  · have hmem : P ∈ (G : Set (PG 3 F)) := by
      rw [hG]; simp only [Finset.mem_union, Finset.mem_coe, Set.mem_union,
        mem_fundamentalPointFinset_iff, mem_fundamentalPointSet_iff] at hP ⊢
      rcases hP with (((hF | h1) | h2) | h3)
      · exact Or.inl (Or.inl (Or.inl hF))
      · exact Or.inl (Or.inl (Or.inr (hG₁'s h1)))
      · exact Or.inl (Or.inr (hG₂'s h2))
      · exact Or.inr (hG₃'s h3)
    exact Finset.mem_coe.mp hmem
  · exact isBalancedQuasiArcPartition_iff_span_eq_univ.mpr
      ⟨by push_cast; rw [coe_fundamentalPointFinset],
        hd₁.mono_right (Finset.coe_subset.mpr hG₁'s),
        hd₂.mono_right (Finset.coe_subset.mpr hG₂'s),
        hd₃.mono_right (Finset.coe_subset.mpr hG₃'s), hG₁'c, hG₂'c, hG₃'c,
        (Finset.coe_subset.mpr hG₁'s).trans hsub₁, (Finset.coe_subset.mpr hG₂'s).trans hsub₂,
        (Finset.coe_subset.mpr hG₃'s).trans hsub₃,
        fun P₁ h₁ P₂ h₂ P₃ h₃ ↦ hspan P₁ (hG₁'s h₁) P₂ (hG₂'s h₂) P₃ (hG₃'s h₃)⟩

theorem IsBalancedQuasiArc.exists_subset_of_le {G : Finset (PG 3 F)} {w x : ℕ}
    (h : IsBalancedQuasiArc G w) (hx : x ≤ w) :
    ∃ G' : Finset (PG 3 F), G' ⊆ G ∧ IsBalancedQuasiArc G' x := by
  rcases (isBalancedQuasiArc_def G w).mp h with ⟨_, _, _, hpart⟩
  obtain ⟨G', G₁', G₂', G₃', hsub, hpart'⟩ := hpart.exists_subset_of_le hx
  exact ⟨G', hsub, (isBalancedQuasiArc_def G' x).mpr ⟨G₁', G₂', G₃', hpart'⟩⟩
end BalancedQuasiArcTheory
end Papers.arxiv_2411_08924
end
