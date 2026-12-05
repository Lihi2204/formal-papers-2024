module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Saaltink, "Mutually orthogoval
   projective and affine spaces", arXiv:2403.12860 (v1), https://arxiv.org/abs/2403.12860. Original
   paper copyright (c) 2024 Mark Saaltink, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2403_12860.HyperplaneOrthogoval

import PaperLib.LinearAlgebra.Projectivization.Subspace
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases

/-!
# Askew Projective Spaces and Half-Dimension-Orthogoval Spaces

Section 5.1 `\label{thm:hyperplane-ortho}` (lines 482–524) and Erratum 5 (`k = 1`), and Section 5.2
half-dimension-orthogovality (`\mathrm{AG}(4, \mathbb{F}_2)` impossibility) for Mark Saaltink,
*Mutually orthogoval projective and affine spaces* (`arXiv:2403.12860v1`), formalized under standard
Lean axioms.

## Main declarations

- Erratum 5 and `\label{thm:hyperplane-ortho}`:
  `not_exists_pair_askew_pg_one`, `not_exists_finset_askew_pg_one`,
  `isAskew_phiInvPerm_smul_of_prime_add_one`,
  `exists_pair_askew_pg_of_prime_add_one`, `exists_finset_askew_pg_of_prime_add_one`,
  `exists_pair_askew_pg_of_prime_add_one_on`,
  `exists_pair_askew_pg_of_prime_add_one_galoisField`.
- Section 5.2 half-dimension-orthogovality and nonexistence for $\mathrm{AG}(4, \mathbb{F}_2)$:
  `AffineSpaceOn.IsHalfDimOrthogoval.isOrthogoval`,
  `ProjectiveSpaceOn.IsHalfDimOrthogoval.isOrthogoval`,
  `not_exists_pair_isHalfDimOrthogoval_ag_four_zmod_two`,
  `not_exists_pair_isHalfDimOrthogoval_ag_four_f2`,
  `not_exists_pair_isHalfDimOrthogoval_ag_four_galoisField`.

## Source correspondence

- `higher-dimensions.tex`, Section 5.1
  (`\label{thm:hyperplane-ortho}`, lines 482–524) and Section 5.2 (lines 528–540).

-/

public section

namespace Papers.arxiv_2403_12860

open scoped Affine LinearAlgebra.Projectivization Polynomial

/-! ### Private Subset, Span, and ZMod 2 Helpers -/

private lemma not_finite_and_ncard_le_iff_exists_subset' {α : Type*} {s : Set α} {k : ℕ} :
    ¬ (s.Finite ∧ s.ncard ≤ k) ↔ ∃ T ⊆ s, T.Finite ∧ T.ncard = k + 1 := by
  constructor
  · intro h
    by_cases hs : s.Finite
    · have hk : k + 1 ≤ s.ncard := by by_contra hlt; exact h ⟨hs, by omega⟩
      obtain ⟨T, hTs, hTcard⟩ := Set.exists_subset_card_eq hk
      exact ⟨T, hTs, hs.subset hTs, hTcard⟩
    · exact Set.Infinite.exists_subset_ncard_eq hs (k + 1)
  · rintro ⟨T, hTs, -, hTcard⟩ ⟨hsfin, hsle⟩
    have := Set.ncard_le_ncard hTs hsfin; omega

private lemma exists_disjoint_subset_ncard_eq' {α : Type*} {s T₀ : Set α} {n : ℕ}
    (hT₀s : T₀ ⊆ s) (hT₀fin : T₀.Finite) (hT₀n : T₀.ncard ≤ n)
    (hs : s.Infinite ∨ (s.Finite ∧ n ≤ s.ncard)) :
    ∃ E ⊆ s, E.Finite ∧ Disjoint T₀ E ∧ (T₀ ∪ E).Finite ∧ (T₀ ∪ E).ncard = n := by
  have hdiff : (s \ T₀).Infinite ∨ ((s \ T₀).Finite ∧ n - T₀.ncard ≤ (s \ T₀).ncard) := by
    rcases hs with hinf | ⟨hfin, hn⟩
    · exact Or.inl (hinf.sdiff hT₀fin)
    · refine Or.inr ⟨hfin.sdiff, ?_⟩; rw [Set.ncard_sdiff hT₀s hT₀fin]; omega
  obtain ⟨E, hEs, hEfin, hEcard⟩ :
      ∃ E ⊆ s \ T₀, E.Finite ∧ E.ncard = n - T₀.ncard := by
    rcases hdiff with hinf | ⟨hfin, hn⟩
    · exact Set.Infinite.exists_subset_ncard_eq hinf (n - T₀.ncard)
    · obtain ⟨E, hEs, hEcard⟩ := Set.exists_subset_card_eq hn
      exact ⟨E, hEs, hfin.subset hEs, hEcard⟩
  have hdisj : Disjoint T₀ E := Set.disjoint_left.mpr fun _ hxT hxE ↦ (hEs hxE).2 hxT
  refine ⟨E, fun _ hx ↦ (hEs hx).1, hEfin, hdisj, hT₀fin.union hEfin, ?_⟩
  rw [Set.ncard_union_eq hdisj hT₀fin hEfin, hEcard]; omega

private lemma affineSpaceOn_exists_mem_subspaces_union' {K : Type*} [DivisionRing K] {d j m : ℕ}
    {X : Type*} {S : AffineSpaceOn K d X} {U T₀ E : Set X} (hU : U ∈ S.subspaces j)
    (hT₀U : T₀ ⊆ U) (hT₀ne : T₀.Nonempty) (hEfin : E.Finite) (hm : j + E.ncard ≤ m)
    (hmd : m ≤ d) : ∃ H ∈ S.subspaces m, T₀ ∪ E ⊆ H := by
  obtain ⟨e, rfl⟩ := S.exists_equiv
  rcases hU with ⟨_, ⟨W, -, hWdim, rfl⟩, rfl⟩
  rw [AffineSpaceOn.exists_mem_subspaces_ofEquiv_subset_iff e (hT₀ne.mono Set.subset_union_left)
    hmd]
  obtain ⟨x₀, hx₀⟩ := hT₀ne
  have hex₀W : e.symm x₀ ∈ W := by obtain ⟨w, hwW, hwx⟩ := hT₀U hx₀; simpa [← hwx] using hwW
  let S₀ : Set (Fin d → K) := (fun y ↦ e.symm y -ᵥ e.symm x₀) '' E
  let M : AffineSubspace K (Fin d → K) :=
    AffineSubspace.mk' (e.symm x₀) (W.direction ⊔ Submodule.span K S₀)
  have hle : affineSpan K (e.symm '' (T₀ ∪ E)) ≤ M := affineSpan_le.mpr <| by
    rintro _ ⟨y, hy, rfl⟩; rw [SetLike.mem_coe, AffineSubspace.mem_mk']
    rcases hy with hyT₀ | hyE
    · obtain ⟨w, hwW, hwy⟩ := hT₀U hyT₀
      exact Submodule.mem_sup_left
        (AffineSubspace.vsub_mem_direction (by simpa [← hwy] using hwW) hex₀W)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨y, hyE, rfl⟩)
  have hdir : (affineSpan K (e.symm '' (T₀ ∪ E))).direction ≤ W.direction ⊔ Submodule.span K S₀ :=
    by simpa [M] using AffineSubspace.direction_le hle
  have hfin_span : Module.finrank K (Submodule.span K S₀) ≤ E.ncard :=
    (finrank_span_le_ncard S₀ (hEfin.image _)).trans (Set.ncard_image_le hEfin)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq W.direction (Submodule.span K S₀)
  have := Submodule.finrank_mono hdir
  omega

private lemma projectiveSpaceOn_exists_mem_flatsOfRank_union' {K : Type*} [DivisionRing K]
    {d r m : ℕ} {X : Type*} {S : ProjectiveSpaceOn K d X} {U T₀ E : Set X}
    (hU : U ∈ S.flatsOfRank r) (hT₀U : T₀ ⊆ U) (hEfin : E.Finite) (hm : r + E.ncard ≤ m)
    (hmd : m ≤ d + 1) : ∃ H ∈ S.flatsOfRank m, T₀ ∪ E ⊆ H := by
  obtain ⟨e, rfl⟩ := S.exists_equiv
  rcases hU with ⟨_, ⟨W, hWdim, rfl⟩, rfl⟩
  rw [ProjectiveSpaceOn.exists_mem_flatsOfRank_ofEquiv_subset_iff e hmd]
  let S₀ : Set (Fin (d + 1) → K) := Projectivization.rep '' (e.symm '' E)
  have hle : Projectivization.Subspace.span (e.symm '' (T₀ ∪ E)) ≤
      (W.submodule ⊔ Submodule.span K S₀).projectivization := by
    rw [Projectivization.Subspace.span_le_subspace_iff]
    rintro _ ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_projectivization_iff_submodule_le,
      Projectivization.submodule_eq, Submodule.span_singleton_le_iff_mem]
    rcases hy with hyT₀ | hyE
    · obtain ⟨w, hwW, hwy⟩ := hT₀U hyT₀
      exact Submodule.mem_sup_left ((Projectivization.Subspace.mem_submodule_iff W
        (Projectivization.rep_ne_zero (e.symm y))).mpr (by simpa [← hwy] using hwW))
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨e.symm y, ⟨y, hyE, rfl⟩, rfl⟩)
  have hsub : (Projectivization.Subspace.span (e.symm '' (T₀ ∪ E))).submodule ≤
      W.submodule ⊔ Submodule.span K S₀ := by
    simpa [Projectivization.Subspace.submodule.apply_symm_apply] using
      Projectivization.Subspace.submodule.monotone hle
  have hfin_span : Module.finrank K (Submodule.span K S₀) ≤ E.ncard :=
    (finrank_span_le_ncard S₀ ((hEfin.image e.symm).image _)).trans
      ((Set.ncard_image_le (hEfin.image e.symm)).trans (Set.ncard_image_le hEfin))
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq W.submodule (Submodule.span K S₀)
  have := Submodule.finrank_mono hsub
  omega

private lemma zmod2_cases' (t : ZMod 2) : t = 0 ∨ t = 1 := by revert t; decide

/-! ### 1. Erratum 5 and `\label{thm:hyperplane-ortho}` (Lines 482–524) -/

section AskewPrimeDim

/-- **Erratum 5 (`k = 1`)**: although `1 + 1 = 2` is prime, `ProjectiveSpaceOn K 1 X` is a
subsingleton, so there cannot exist two distinct askew `PG(1, K)` structures on any point set. -/
theorem not_exists_pair_askew_pg_one (K X : Type*) [DivisionRing K] :
    ¬ ∃ S₁ S₂ : ProjectiveSpaceOn K 1 X, S₁ ≠ S₂ ∧ S₁.IsAskew S₂ := by
  rintro ⟨S₁, S₂, hne, -⟩; exact hne (Subsingleton.elim S₁ S₂)

/-- `Finset`-cardinality form of `not_exists_pair_askew_pg_one`. -/
theorem not_exists_finset_askew_pg_one (K X : Type*) [DivisionRing K] :
    ¬ ∃ calS : Finset (ProjectiveSpaceOn K 1 X),
      calS.card = 2 ∧
        (calS : Set (ProjectiveSpaceOn K 1 X)).Pairwise ProjectiveSpaceOn.IsAskew := by
  rintro ⟨calS, hcard, -⟩; have hle := Finset.card_le_one_of_subsingleton calS; omega

private lemma two_le_natDegree_minpoly_of_notMem_range {K L : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] {u : L} (hu : u ∉ Set.range (algebraMap K L)) :
    2 ≤ (minpoly K u).natDegree := by
  have hu_int : IsIntegral K u := Algebra.IsIntegral.isIntegral u
  have hpos : 0 < (minpoly K u).natDegree := minpoly.natDegree_pos hu_int
  have hne1 : (minpoly K u).natDegree ≠ 1 := by
    rw [← IntermediateField.adjoin.finrank hu_int, ne_eq,
      IntermediateField.finrank_adjoin_simple_eq_one_iff, IntermediateField.mem_bot]
    exact hu
  omega

private lemma C_mul_X_add_C_ne_zero {K : Type*} [Field K] {a : K} (ha : a ≠ 0) (b : K) :
    Polynomial.C a * Polynomial.X + Polynomial.C b ≠ 0 := fun h ↦ by
  have h1 : (Polynomial.C a * Polynomial.X).natDegree = 1 := by
    simpa using Polynomial.natDegree_C_mul_X_pow 1 a ha
  have h2 : (Polynomial.C b).natDegree < (Polynomial.C a * Polynomial.X).natDegree := by
    rw [h1, Polynomial.natDegree_C]; exact zero_lt_one
  have hdeg := Polynomial.natDegree_add_eq_left_of_natDegree_lt h2
  rw [h, Polynomial.natDegree_zero, h1] at hdeg
  exact one_ne_zero hdeg.symm

/-- Over any field extension `L / K` of prime degree `k + 1`, the space `S` and its image
`phiInvPerm • S` under $\Phi_{-1} : [v] \mapsto [v^{-1}]$ are askew
(`higher-dimensions.tex`, lines 485–524). -/
theorem isAskew_phiInvPerm_smul_of_prime_add_one {K L : Type*} [Field K] [Field L] [Algebra K L]
    {k : ℕ} (hk_prime : (k + 1).Prime) (eV : (Fin (k + 1) → K) ≃ₗ[K] L) :
    (ProjectiveSpaceOn.ofLinearEquiv eV (Equiv.refl (ℙ K L))).IsAskew
      (phiInvPerm (K := K) (L := L) •
        ProjectiveSpaceOn.ofLinearEquiv eV (Equiv.refl (ℙ K L))) := by
  let S := ProjectiveSpaceOn.ofLinearEquiv eV (Equiv.refl (ℙ K L))
  change S.IsAskew (phiInvPerm (K := K) (L := L) • S)
  have : FiniteDimensional K L := Module.Finite.equiv eV
  have hfinL : Module.finrank K L = k + 1 := by
    simpa [Module.finrank_fin_fun] using eV.finrank_eq.symm
  have hhalf : ∀ l ∈ S.lines, S.InGeneralLinearPosition (phiInvPerm '' l) := by
    intro l hl
    rw [ProjectiveSpaceOn.inGeneralLinearPosition_ofLinearEquiv_iff_inGeneralPosition,
      Projectivization.inGeneralPosition_iff]
    intro s hscard; classical
    rw [ProjectiveSpaceOn.lines_eq_flatsOfRank_two,
      ProjectiveSpaceOn.mem_flatsOfRank_ofLinearEquiv_iff] at hl
    obtain ⟨W, hWdim, hWcoe⟩ := hl
    dsimp only [Equiv.coe_refl, Set.image_id'] at hWcoe; subst hWcoe
    let b := Module.Basis.ofVectorSpace K W.submodule
    have hb_card : Fintype.card (Module.Basis.ofVectorSpaceIndex K W.submodule) = 2 := by
      have _ : FiniteDimensional K W.submodule := Module.finite_of_finrank_eq_succ hWdim
      let _ : Fintype (Module.Basis.ofVectorSpaceIndex K W.submodule) := Fintype.ofFinite _
      rw [← Module.finrank_eq_card_basis b, hWdim]
    let b2 : Module.Basis (Fin 2) K W.submodule := b.reindex (Fintype.equivFinOfCardEq hb_card)
    let P : L := (b2 0).1; let Q : L := (b2 1).1
    have hPQ_li : LinearIndependent K ![P, Q] := by
      have hli : LinearIndependent K (fun i : Fin 2 ↦ (b2 i : L)) :=
        b2.linearIndependent.map' W.submodule.subtype
          (LinearMap.ker_eq_bot.mpr Subtype.coe_injective)
      convert hli using 1; ext i; fin_cases i <;> rfl
    have hQ0 : Q ≠ 0 := hPQ_li.ne_zero 1
    let R : L := P / Q
    have hR_notMem : R ∉ Set.range (algebraMap K L) := fun ⟨c, hc⟩ ↦
      (linearIndependent_fin2.mp hPQ_li).2 c
        (by dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]
            rw [Algebra.smul_def, hc, div_mul_cancel₀ _ hQ0])
    have hmin_deg : (minpoly K R).natDegree = k + 1 := by
      have hge := two_le_natDegree_minpoly_of_notMem_range hR_notMem
      have hdvd := minpoly.degree_dvd (Algebra.IsIntegral.isIntegral (R := K) R)
      rw [hfinL] at hdvd; exact (Nat.dvd_prime hk_prime).mp hdvd |>.resolve_left (by omega)
    let g : s → ℙ K L := fun x ↦ phiInvPerm x.1.1
    have hg_inj : Function.Injective g := fun _ _ hxy ↦
      Subtype.ext (Subtype.ext (phiInvPerm.injective hxy))
    have hg_sq : ∀ x : s, phiInvPerm (g x) = x.1.1 := fun x ↦ by
      simpa [g, phiInvPerm_inv] using phiInvPerm.left_inv x.1.1
    have hg_mem : ∀ x : s, g x ∈ (W : Set (ℙ K L)) := fun x ↦ by
      obtain ⟨p₀, hp₀W, hp₀x⟩ := x.1.2
      have hsq : phiInvPerm (phiInvPerm p₀) = p₀ := by
        simpa [phiInvPerm_inv] using phiInvPerm.left_inv p₀
      simpa [g, ← hp₀x, hsq] using hp₀W
    have hcoeff : ∀ x : s, ∃ a b : K, a • P + b • Q = (g x).rep := fun x ↦ by
      have hpW : (g x).rep ∈ W.submodule :=
        (Projectivization.Subspace.mem_submodule_iff W (g x).rep_ne_zero).mpr
          (by simpa [(g x).mk_rep] using hg_mem x)
      have hrep := congrArg Subtype.val (b2.sum_repr ⟨(g x).rep, hpW⟩)
      simp only [Fin.sum_univ_two, Submodule.coe_add, SetLike.val_smul] at hrep
      exact ⟨b2.repr ⟨(g x).rep, hpW⟩ 0, b2.repr ⟨(g x).rep, hpW⟩ 1, hrep⟩
    choose a b hab using hcoeff
    have hdet_ne : ∀ x y : s, x ≠ y → a x * b y - a y * b x ≠ 0 := fun x y hxy hdet ↦ by
      have hdet' : a x * b y = a y * b x := sub_eq_zero.mp hdet
      have hmk_eq : Projectivization.mk K (g x).rep (g x).rep_ne_zero =
          Projectivization.mk K (g y).rep (g y).rep_ne_zero := by
        by_cases hax : a x = 0
        · have hbx : b x ≠ 0 := fun h0 ↦ (g x).rep_ne_zero
            (by rw [← hab x, hax, h0, zero_smul, zero_smul, add_zero])
          have hay : a y = 0 :=
            (mul_eq_zero.mp (by rw [← hdet', hax, zero_mul] : a y * b x = 0)).resolve_right hbx
          refine (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨b x / b y, ?_⟩
          have hby : b y ≠ 0 := fun h0 ↦ (g y).rep_ne_zero
            (by rw [← hab y, hay, h0, zero_smul, zero_smul, add_zero])
          rw [← hab x, ← hab y, hax, hay, zero_smul, zero_add, zero_add, smul_smul,
            div_mul_cancel₀ _ hby]
        · refine (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨a x / a y, ?_⟩
          have hay : a y ≠ 0 := fun h0 ↦ by
            have hbx0 : a x * b y = 0 := by rw [hdet', h0, zero_mul]
            rcases mul_eq_zero.mp hbx0 with h | h
            · exact hax h
            · exact (g y).rep_ne_zero (by rw [← hab y, h0, h, zero_smul, zero_smul, add_zero])
          rw [← hab x, ← hab y, smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ hay,
            show a x / a y * b y = b x by
              rw [div_mul_eq_mul_div, hdet', mul_div_cancel_left₀ _ hay]]
      rw [(g x).mk_rep, (g y).mk_rep] at hmk_eq
      exact hxy (hg_inj hmk_eq)
    by_contra hnot_ind
    have hnot_li : ¬ LinearIndependent K (fun x : s ↦ (g x).rep⁻¹) := fun hli ↦ by
      apply hnot_ind
      have hind := Projectivization.Independent.mk (fun x : s ↦ (g x).rep⁻¹)
        (fun x ↦ inv_ne_zero (g x).rep_ne_zero) hli
      have hfun : (fun i : s ↦ (Equiv.refl (ℙ K L)).symm i.1.1) =
          (fun i : s ↦ Projectivization.mk K (g i).rep⁻¹ (inv_ne_zero (g i).rep_ne_zero)) := by
        ext x; dsimp only [Equiv.refl_symm, Equiv.coe_refl]
        rw [← phiInvPerm_mk (g x).rep (g x).rep_ne_zero, Projectivization.mk_rep, hg_sq x]; rfl
      rwa [hfun]
    obtain ⟨d, hdsum, x₀, hdx₀⟩ := Fintype.not_linearIndependent_iff.mp hnot_li
    let Lval : s → L := fun x ↦ algebraMap K L (a x) * R + algebraMap K L (b x)
    have hrep_eq : ∀ x : s, (g x).rep = Q * Lval x := fun x ↦ by
      rw [← hab x, Algebra.smul_def, Algebra.smul_def]
      have hPR : Q * R = P := mul_div_cancel₀ P hQ0
      dsimp only [Lval]
      calc algebraMap K L (a x) * P + algebraMap K L (b x) * Q
          = algebraMap K L (a x) * (Q * R) + algebraMap K L (b x) * Q := by rw [hPR]
        _ = Q * (algebraMap K L (a x) * R + algebraMap K L (b x)) := by ring
    have hLval_ne : ∀ x : s, Lval x ≠ 0 := fun x h0 ↦
      (g x).rep_ne_zero (by rw [hrep_eq x, h0, mul_zero])
    have hsum_R : (∑ x : s, algebraMap K L (d x) * (Lval x)⁻¹) = 0 := by
      have hqsum : Q⁻¹ * (∑ x : s, algebraMap K L (d x) * (Lval x)⁻¹) = 0 := by
        rw [Finset.mul_sum]
        calc ∑ x : s, Q⁻¹ * (algebraMap K L (d x) * (Lval x)⁻¹)
            = ∑ x : s, d x • (g x).rep⁻¹ := Finset.sum_congr rfl fun x _ ↦ by
              rw [hrep_eq x, mul_inv_rev, Algebra.smul_def]; ring
          _ = 0 := hdsum
      exact (mul_eq_zero.mp hqsum).resolve_left (inv_ne_zero hQ0)
    let f : K[X] := ∑ x : s, Polynomial.C (d x) * ∏ y ∈ (Finset.univ : Finset s).erase x,
      (Polynomial.C (a y) * Polynomial.X + Polynomial.C (b y))
    have hf_deg : f.natDegree ≤ k := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun x _ ↦ ?_
      refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
      have h1 : ∀ y ∈ (Finset.univ : Finset s).erase x,
          (Polynomial.C (a y) * Polynomial.X + Polynomial.C (b y)).natDegree ≤ 1 := fun y _ ↦ by
        compute_degree!
      have hcard_er : ((Finset.univ : Finset s).erase x).card ≤ k := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_coe]
        have hspos : 1 ≤ s.card := Finset.card_pos.mpr ⟨x₀.1, x₀.2⟩
        omega
      exact (Finset.sum_le_card_nsmul _ _ 1 h1).trans (by simpa using hcard_er)
    have hf_aeval : Polynomial.aeval R f = 0 := by
      let D : L := ∏ y : s, Lval y
      have hae_term : ∀ x : s,
          Polynomial.aeval R (Polynomial.C (d x) * ∏ y ∈ (Finset.univ : Finset s).erase x,
            (Polynomial.C (a y) * Polynomial.X + Polynomial.C (b y))) =
            D * (algebraMap K L (d x) * (Lval x)⁻¹) := fun x ↦ by
        simp only [map_mul, map_prod, map_add, Polynomial.aeval_C, Polynomial.aeval_X]
        have hD_split : Lval x * ∏ y ∈ (Finset.univ : Finset s).erase x, Lval y = D :=
          Finset.mul_prod_erase Finset.univ Lval (Finset.mem_univ x)
        have hprod_eq : ∏ y ∈ (Finset.univ : Finset s).erase x, Lval y = D * (Lval x)⁻¹ := by
          rw [← hD_split, mul_comm (Lval x), mul_assoc, mul_inv_cancel₀ (hLval_ne x), mul_one]
        change algebraMap K L (d x) * ∏ y ∈ Finset.univ.erase x, Lval y = _
        rw [hprod_eq]; ring
      rw [map_sum]; simp_rw [hae_term, ← Finset.mul_sum, hsum_R, mul_zero]
    have hf_zero : f = 0 := by
      by_contra hfne
      have hle := Polynomial.natDegree_le_of_dvd (minpoly.dvd K R hf_aeval) hfne; omega
    have hd_zero_of_a : ∀ x : s, a x ≠ 0 → d x = 0 := fun x hax ↦ by
      have heval : f.eval (-b x / a x) = 0 := by rw [hf_zero, Polynomial.eval_zero]
      simp only [f, ← Polynomial.coe_evalRingHom, map_sum, map_mul, map_prod, map_add] at heval
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X] at heval
      have hterm0 : ∀ x' ∈ (Finset.univ : Finset s), x' ≠ x →
          d x' * ∏ y ∈ (Finset.univ : Finset s).erase x', (a y * (-b x / a x) + b y) = 0 :=
        fun x' _ hx' ↦ by
          have hmem : x ∈ (Finset.univ : Finset s).erase x' :=
            Finset.mem_erase.mpr ⟨hx'.symm, Finset.mem_univ x⟩
          rw [Finset.prod_eq_zero hmem (by field_simp [hax]; ring), mul_zero]
      rw [Finset.sum_eq_single x hterm0 (fun h ↦ absurd (Finset.mem_univ x) h)] at heval
      have hprod_ne : (∏ y ∈ (Finset.univ : Finset s).erase x, (a y * (-b x / a x) + b y)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro y hy
        rw [show a y * (-b x / a x) + b y = (a x * b y - a y * b x) / a x by field_simp [hax]; ring]
        exact div_ne_zero (hdet_ne x y (Finset.mem_erase.mp hy).1.symm) hax
      exact (mul_eq_zero.mp heval).resolve_right hprod_ne
    by_cases hax₀ : a x₀ = 0
    · have hrest : ∀ x ∈ (Finset.univ : Finset s), x ≠ x₀ → d x = 0 := fun x _ hxx₀ ↦
        hd_zero_of_a x fun hax ↦
          hdet_ne x₀ x hxx₀.symm (by rw [hax₀, hax, zero_mul, zero_mul, sub_zero])
      have hterm_zero : ∀ x ∈ (Finset.univ : Finset s), x ≠ x₀ →
          Polynomial.C (d x) * ∏ y ∈ (Finset.univ : Finset s).erase x,
            (Polynomial.C (a y) * Polynomial.X + Polynomial.C (b y)) = 0 := fun x hx hxx₀ ↦ by
        rw [hrest x hx hxx₀, map_zero, zero_mul]
      have hf_single : f = Polynomial.C (d x₀) * ∏ y ∈ (Finset.univ : Finset s).erase x₀,
          (Polynomial.C (a y) * Polynomial.X + Polynomial.C (b y)) :=
        Finset.sum_eq_single x₀ hterm_zero (fun h ↦ absurd (Finset.mem_univ x₀) h)
      rw [hf_zero] at hf_single
      have hprod_poly_ne : (∏ y ∈ (Finset.univ : Finset s).erase x₀,
          (Polynomial.C (a y) * Polynomial.X + Polynomial.C (b y))) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro y hy
        exact C_mul_X_add_C_ne_zero (fun hay ↦
          hdet_ne x₀ y (Finset.mem_erase.mp hy).1.symm
            (by rw [hax₀, hay, zero_mul, zero_mul, sub_zero])) _
      have hCd : Polynomial.C (d x₀) = 0 :=
        (mul_eq_zero.mp hf_single.symm).resolve_right hprod_poly_ne
      exact hdx₀ (Polynomial.C_eq_zero.mp hCd)
    · exact hdx₀ (hd_zero_of_a x₀ hax₀)
  refine ⟨fun l hl ↦ ?_, fun l hl ↦ ?_⟩
  · have hl_eq : phiInvPerm (K := K) (L := L) '' (phiInvPerm (K := K) (L := L) '' l) = l := by
      rw [Set.image_image]; ext p
      have hsq : ∀ q : ℙ K L, phiInvPerm (phiInvPerm q) = q := fun q ↦ by
        simpa [phiInvPerm_inv] using phiInvPerm.left_inv q
      simp [hsq]
    have h1 : S.InGeneralLinearPosition (phiInvPerm '' l) := hhalf l hl
    rw [← ProjectiveSpaceOn.inGeneralLinearPosition_smul_iff phiInvPerm, hl_eq] at h1
    exact h1
  · rw [ProjectiveSpaceOn.lines_smul] at hl
    obtain ⟨l₀, hl₀, rfl⟩ := hl
    exact hhalf l₀ hl₀

/-- **Askew projective spaces (`\label{thm:hyperplane-ortho}`, lines 482–484)**: for any finite
field `F` and `k ≥ 2` with `k + 1` prime, there exist two distinct askew projective spaces
`S₁ ≠ S₂ : ProjectiveSpaceOn F k (ℙ F (Fin (k + 1) → F))`. -/
theorem exists_pair_askew_pg_of_prime_add_one {F : Type*} [Field F] [Finite F] {k : ℕ}
    (hk2 : 2 ≤ k) (hk_prime : (k + 1).Prime) :
    ∃ S₁ S₂ : ProjectiveSpaceOn F k (ℙ F (Fin (k + 1) → F)), S₁ ≠ S₂ ∧ S₁.IsAskew S₂ := by
  obtain ⟨L, _, _, _, hfin, _⟩ := exists_finite_field_extension F (m := k + 1) (by omega)
  let eV : (Fin (k + 1) → F) ≃ₗ[F] L :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun, hfin])
  let S₀ := ProjectiveSpaceOn.ofLinearEquiv eV (Equiv.refl (ℙ F L))
  have haskew₀ : S₀.IsAskew (phiInvPerm (K := F) (L := L) • S₀) :=
    isAskew_phiInvPerm_smul_of_prime_add_one hk_prime eV
  have hne₀ : S₀ ≠ phiInvPerm (K := F) (L := L) • S₀ := fun heq ↦ by
    have horth : S₀.IsOrthogoval (phiInvPerm (K := F) (L := L) • S₀) := haskew₀.isOrthogoval hk2
    rw [← heq] at horth; exact S₀.not_isOrthogoval_self (by omega) horth
  let φ := (Projectivization.mapEquiv eV).symm
  exact ⟨S₀.map φ, (phiInvPerm (K := F) (L := L) • S₀).map φ,
    fun heq ↦ hne₀ (ProjectiveSpaceOn.map_injective φ heq),
    (ProjectiveSpaceOn.isAskew_map_iff φ).mpr haskew₀⟩

/-- `Finset` form of `exists_pair_askew_pg_of_prime_add_one`. -/
theorem exists_finset_askew_pg_of_prime_add_one {F : Type*} [Field F] [Finite F] {k : ℕ}
    (hk2 : 2 ≤ k) (hk_prime : (k + 1).Prime) :
    ∃ calS : Finset (ProjectiveSpaceOn F k (ℙ F (Fin (k + 1) → F))),
      calS.card = 2 ∧
        (calS : Set (ProjectiveSpaceOn F k (ℙ F (Fin (k + 1) → F)))).Pairwise
          ProjectiveSpaceOn.IsAskew := by
  obtain ⟨S₁, S₂, hne, hask⟩ := exists_pair_askew_pg_of_prime_add_one (F := F) hk2 hk_prime
  classical
  refine ⟨{S₁, S₂}, Finset.card_pair hne, ?_⟩
  rw [Finset.coe_insert, Finset.coe_singleton, Set.pairwise_insert]
  refine ⟨Set.pairwise_singleton _ _, fun y hy _ ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp hy]; exact ⟨hask, hask.symm⟩

/-- Point-set transport form of `exists_pair_askew_pg_of_prime_add_one` on any `X` with
`eX : ℙ F (Fin (k + 1) → F) ≃ X`. -/
theorem exists_pair_askew_pg_of_prime_add_one_on {F X : Type*} [Field F] [Finite F] {k : ℕ}
    (hk2 : 2 ≤ k) (hk_prime : (k + 1).Prime) (eX : ℙ F (Fin (k + 1) → F) ≃ X) :
    ∃ S₁ S₂ : ProjectiveSpaceOn F k X, S₁ ≠ S₂ ∧ S₁.IsAskew S₂ := by
  obtain ⟨S₁, S₂, hne, hask⟩ := exists_pair_askew_pg_of_prime_add_one (F := F) hk2 hk_prime
  exact ⟨S₁.map eX, S₂.map eX, fun h ↦ hne (ProjectiveSpaceOn.map_injective eX h),
    (ProjectiveSpaceOn.isAskew_map_iff eX).mpr hask⟩

/-- `GaloisField p e` specialization of `exists_pair_askew_pg_of_prime_add_one`. -/
theorem exists_pair_askew_pg_of_prime_add_one_galoisField (p : ℕ) [Fact p.Prime] (e : ℕ)
    {k : ℕ} (hk2 : 2 ≤ k) (hk_prime : (k + 1).Prime) :
    ∃ S₁ S₂ : ProjectiveSpaceOn (GaloisField p e) k
        (ℙ (GaloisField p e) (Fin (k + 1) → GaloisField p e)),
      S₁ ≠ S₂ ∧ S₁.IsAskew S₂ :=
  exists_pair_askew_pg_of_prime_add_one (F := GaloisField p e) hk2 hk_prime

end AskewPrimeDim

/-! ### 2. Section 5.2: Half-Dimension-Orthogoval Spaces and $\mathrm{AG}(4, \mathbb{F}_2)$ -/

section HalfDimOrthogoval

private lemma add_two_le_four_pow {k : ℕ} (hk : 1 ≤ k) : k + 2 ≤ 4 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => have hpow : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide); rw [pow_succ]; omega

private lemma affineSpaceOn_univ_infinite_or_card_ge {K : Type*} [DivisionRing K] {k : ℕ}
    {X : Type*} (hk : 1 ≤ k) (S : AffineSpaceOn K (2 * k) X) :
    (Set.univ : Set X).Infinite ∨
      ((Set.univ : Set X).Finite ∧ k + 2 ≤ (Set.univ : Set X).ncard) := by
  obtain ⟨e, _⟩ := S.exists_equiv
  by_cases hK : Finite K
  · have : Finite X := Finite.of_equiv _ e
    refine Or.inr ⟨Set.finite_univ, ?_⟩
    rw [Set.ncard_univ, S.natCard_points]
    have h4 : 4 ^ k = 2 ^ (2 * k) := by rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
    exact (add_two_le_four_pow hk).trans
      (h4 ▸ Nat.pow_le_pow_left (Finite.one_lt_card : 1 < Nat.card K) (2 * k))
  · have : Infinite K := not_finite_iff_infinite.mp hK
    have : Infinite X := Infinite.of_injective (fun a : K ↦ e (fun _ ↦ a)) fun _ _ h ↦
      congrFun (e.injective h) ⟨0, by omega⟩
    exact Or.inl Set.infinite_univ

private lemma projectiveSpaceOn_univ_infinite_or_card_ge {K : Type*} [DivisionRing K] {k : ℕ}
    {X : Type*} (hk : 1 ≤ k) (S : ProjectiveSpaceOn K (2 * k) X) :
    (Set.univ : Set X).Infinite ∨
      ((Set.univ : Set X).Finite ∧ k + 2 ≤ (Set.univ : Set X).ncard) := by
  obtain ⟨e, _⟩ := S.exists_equiv
  let emb : (Fin (2 * k) → K) → X := fun v ↦
    e (Projectivization.mk K (Fin.cons (1 : K) v) fun h ↦
      (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrFun h 0))
  have hemb_inj : Function.Injective emb := fun v₁ v₂ h ↦ by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp (e.injective h)
    have hc0 : c = 1 := by simpa using congrFun hc 0
    ext i; exact (by simpa [hc0] using congrFun hc i.succ : v₂ i = v₁ i).symm
  by_cases hK : Finite K
  · have : Finite (ℙ K (Fin (2 * k + 1) → K)) := inferInstance
    have : Finite X := Finite.of_equiv _ e
    let _ : Fintype (Fin (2 * k) → K) := Fintype.ofFinite _
    let _ : Fintype X := Fintype.ofFinite _
    refine Or.inr ⟨Set.finite_univ, ?_⟩
    rw [Set.ncard_univ]
    have hcard_le : Nat.card (Fin (2 * k) → K) ≤ Nat.card X := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_le_of_injective emb hemb_inj
    rw [Nat.card_fun, Nat.card_fin] at hcard_le
    have h4 : 4 ^ k = 2 ^ (2 * k) := by rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
    exact ((add_two_le_four_pow hk).trans
      (h4 ▸ Nat.pow_le_pow_left (Finite.one_lt_card : 1 < Nat.card K) (2 * k))).trans hcard_le
  · have : Infinite K := not_finite_iff_infinite.mp hK
    have : Infinite X := Infinite.of_injective (fun a : K ↦ emb (fun _ ↦ a)) fun _ _ h ↦
      congrFun (hemb_inj h) ⟨0, by omega⟩
    exact Or.inl Set.infinite_univ

/-- For every `1 ≤ k` and division ring `K`, half-dimension-orthogoval $2k$-dimensional affine
spaces are line-orthogoval (`higher-dimensions.tex`, line 537). -/
theorem AffineSpaceOn.IsHalfDimOrthogoval.isOrthogoval {K : Type*} [DivisionRing K] {k : ℕ}
    {X : Type*} (hk : 1 ≤ k) {S₁ S₂ : AffineSpaceOn K (2 * k) X}
    (h : S₁.IsHalfDimOrthogoval S₂) : S₁.IsOrthogoval S₂ := by
  intro l₁ hl₁ l₂ hl₂; by_contra hbad
  obtain ⟨T₀, hT₀, hT₀fin, hT₀card⟩ := not_finite_and_ncard_le_iff_exists_subset'.mp hbad
  rw [Set.subset_inter_iff] at hT₀
  obtain ⟨E, -, hEfin, hdisj, hTfin, hTcard⟩ := exists_disjoint_subset_ncard_eq'
    (Set.subset_univ T₀) hT₀fin (n := k + 2) (by omega)
    (affineSpaceOn_univ_infinite_or_card_ge hk S₁)
  have hEcard : E.ncard = k - 1 := by
    rw [Set.ncard_union_eq hdisj hT₀fin hEfin, hT₀card] at hTcard; omega
  have hT₀ne : T₀.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨U₁, hU₁, hTU₁⟩ := affineSpaceOn_exists_mem_subspaces_union' hl₁ hT₀.1 hT₀ne hEfin
    (m := k) (by omega) (by omega)
  obtain ⟨U₂, hU₂, hTU₂⟩ := affineSpaceOn_exists_mem_subspaces_union' hl₂ hT₀.2 hT₀ne hEfin
    (m := k) (by omega) (by omega)
  have hle := Set.ncard_le_ncard (Set.subset_inter hTU₁ hTU₂) (h U₁ hU₁ U₂ hU₂).1
  have hbound := (h U₁ hU₁ U₂ hU₂).2; omega

/-- For every `1 ≤ k` and division ring `K`, half-dimension-orthogoval $2k$-dimensional projective
spaces are line-orthogoval. -/
theorem ProjectiveSpaceOn.IsHalfDimOrthogoval.isOrthogoval {K : Type*} [DivisionRing K] {k : ℕ}
    {X : Type*} (hk : 1 ≤ k) {S₁ S₂ : ProjectiveSpaceOn K (2 * k) X}
    (h : S₁.IsHalfDimOrthogoval S₂) : S₁.IsOrthogoval S₂ := by
  intro l₁ hl₁ l₂ hl₂; by_contra hbad
  obtain ⟨T₀, hT₀, hT₀fin, hT₀card⟩ := not_finite_and_ncard_le_iff_exists_subset'.mp hbad
  rw [Set.subset_inter_iff] at hT₀
  obtain ⟨E, -, hEfin, hdisj, hTfin, hTcard⟩ := exists_disjoint_subset_ncard_eq'
    (Set.subset_univ T₀) hT₀fin (n := k + 2) (by omega)
    (projectiveSpaceOn_univ_infinite_or_card_ge hk S₁)
  have hEcard : E.ncard = k - 1 := by
    rw [Set.ncard_union_eq hdisj hT₀fin hEfin, hT₀card] at hTcard; omega
  obtain ⟨U₁, hU₁, hTU₁⟩ := projectiveSpaceOn_exists_mem_flatsOfRank_union' hl₁ hT₀.1 hEfin
    (m := k + 1) (by omega) (by omega)
  obtain ⟨U₂, hU₂, hTU₂⟩ := projectiveSpaceOn_exists_mem_flatsOfRank_union' hl₂ hT₀.2 hEfin
    (m := k + 1) (by omega) (by omega)
  have hle := Set.ncard_le_ncard (Set.subset_inter hTU₁ hTU₂) (h U₁ hU₁ U₂ hU₂).1
  have hbound := (h U₁ hU₁ U₂ hU₂).2; omega

private def dot2 (u v : Fin 4 → ZMod 2) : ZMod 2 := ∑ i : Fin 4, u i * v i

private lemma dot2_comm (u v : Fin 4 → ZMod 2) : dot2 u v = dot2 v u := by
  simp only [dot2, mul_comm]

private lemma dot2_zero_left (v : Fin 4 → ZMod 2) : dot2 0 v = 0 := by simp [dot2]

private lemma dot2_add_left (u₁ u₂ v : Fin 4 → ZMod 2) :
    dot2 (u₁ + u₂) v = dot2 u₁ v + dot2 u₂ v := by
  simp only [dot2, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma dot2_add_right (u v₁ v₂ : Fin 4 → ZMod 2) :
    dot2 u (v₁ + v₂) = dot2 u v₁ + dot2 u v₂ := by
  rw [dot2_comm, dot2_add_left, dot2_comm v₁ u, dot2_comm v₂ u]

private def sign2 (t : ZMod 2) : ℤ := if t = 0 then 1 else -1

private lemma sign2_add (a b : ZMod 2) : sign2 (a + b) = sign2 a * sign2 b := by
  rcases zmod2_cases' a with rfl | rfl <;> rcases zmod2_cases' b with rfl | rfl <;> decide

private lemma sign2_eq_sub (a : ZMod 2) : sign2 a = 1 - 2 * (a.val : ℤ) := by
  rcases zmod2_cases' a with rfl | rfl <;> decide

private lemma sum_sign2_dot2 (v : Fin 4 → ZMod 2) :
    (∑ u : Fin 4 → ZMod 2, sign2 (dot2 u v)) = if v = 0 then 16 else 0 := by
  by_cases hv : v = 0
  · subst hv; simp [dot2, sign2, ZMod.card]
  · simp only [hv, ↓reduceIte]
    have hex : ∃ i₀ : Fin 4, v i₀ = 1 := by
      by_contra hno; apply hv; ext i
      exact (zmod2_cases' (v i)).resolve_right (not_exists.mp hno i)
    obtain ⟨i₀, hi₀⟩ := hex
    let τ : (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2) := fun u ↦ Function.update u i₀ (u i₀ + 1)
    have hinv : Function.Involutive τ := fun u ↦ by
      ext j; by_cases hj : j = i₀
      · subst hj; simp only [τ, Function.update_self]
        rcases zmod2_cases' (u j) with h | h <;> simp only [h] <;> decide
      · simp [τ, hj]
    have hdot : ∀ u : Fin 4 → ZMod 2, dot2 (τ u) v = dot2 u v + 1 := fun u ↦ by
      simp only [dot2]
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ τ u i * v i) (Finset.mem_univ i₀),
        ← Finset.add_sum_erase Finset.univ (fun i ↦ u i * v i) (Finset.mem_univ i₀)]
      have hrest : (∑ i ∈ Finset.univ.erase i₀, τ u i * v i) =
          ∑ i ∈ Finset.univ.erase i₀, u i * v i := Finset.sum_congr rfl fun i hi ↦ by
        simp [τ, Function.update_of_ne (Finset.mem_erase.mp hi).1]
      rw [hrest]; simp only [τ, Function.update_self, hi₀, mul_one]; ring
    have hneg : ∀ u : Fin 4 → ZMod 2, sign2 (dot2 (τ u) v) = -sign2 (dot2 u v) := fun u ↦ by
      rw [hdot u]; rcases zmod2_cases' (dot2 u v) with h | h <;> simp only [h, sign2] <;> decide
    have heq := Fintype.sum_bijective τ hinv.bijective
      (fun u ↦ -sign2 (dot2 u v)) (fun u ↦ sign2 (dot2 u v)) (fun u ↦ (hneg u).symm)
    simp only [Finset.sum_neg_distrib] at heq; omega

private lemma sum_dot2_eq_zero (a : Fin 4 → ZMod 2) : (∑ x : Fin 4 → ZMod 2, dot2 a x) = 0 := by
  have hsum : (∑ x : Fin 4 → ZMod 2, x) = 0 := by decide
  calc ∑ x, dot2 a x = ∑ i : Fin 4, a i * (∑ x : Fin 4 → ZMod 2, x) i := by
        simp only [dot2, Finset.sum_apply]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    _ = 0 := by rw [hsum]; simp

private lemma card_degenerate_zero_sum_le (f : Equiv.Perm (Fin 4 → ZMod 2))
    (hf : ∀ x y z w : Fin 4 → ZMod 2,
      x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
      x + y + z + w = 0 → f x + f y + f z + f w ≠ 0) :
    (Finset.univ.filter (fun p : (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2) ×
        (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2) ↦
      p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = 0 ∧
      f p.1 + f p.2.1 + f p.2.2.1 + f p.2.2.2 = 0)).card ≤ 736 := by
  let T := Finset.univ.filter (fun p : (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2) ×
      (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2) ↦
    p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = 0 ∧ f p.1 + f p.2.1 + f p.2.2.1 + f p.2.2.2 = 0)
  have hchar2 : ∀ a : Fin 4 → ZMod 2, a + a = 0 := fun a ↦ by
    ext i
    rcases zmod2_cases' (a i) with h | h <;> simp only [Pi.add_apply, Pi.zero_apply, h] <;> rfl
  have hadd_eq : ∀ a b : Fin 4 → ZMod 2, a + b = 0 ↔ a = b := fun a b ↦
    ⟨fun h ↦ by calc a = a + (b + b) := by rw [hchar2 b, add_zero]
      _ = (a + b) + b := by rw [add_assoc]
      _ = b := by rw [h, zero_add], fun h ↦ h ▸ hchar2 a⟩
  let A₀ := Finset.univ.image (fun x : Fin 4 → ZMod 2 ↦ (x, x, x, x))
  let off := (Finset.univ : Finset (Fin 4 → ZMod 2)).offDiag
  let B₁ := off.image (fun p ↦ (p.1, p.1, p.2, p.2))
  let B₂ := off.image (fun p ↦ (p.1, p.2, p.1, p.2))
  let B₃ := off.image (fun p ↦ (p.1, p.2, p.2, p.1))
  have hT_sub : T ⊆ A₀ ∪ B₁ ∪ B₂ ∪ B₃ := by
    rintro ⟨x, y, z, w⟩ hmem
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rcases hmem with ⟨hxyzw, hfxyzw⟩
    have hpair : (x = y ∧ z = w) ∨ (x = z ∧ y = w) ∨ (x = w ∧ y = z) := by
      by_cases hxy : x = y
      · exact Or.inl ⟨hxy, (hadd_eq z w).mp (by simpa [hxy, hchar2 y] using hxyzw)⟩
      · by_cases hxz : x = z
        · exact Or.inr (Or.inl ⟨hxz, (hadd_eq y w).mp
            (by rw [show x + y + z + w = (x + x) + (y + w) by rw [hxz]; abel,
              hchar2 x, zero_add] at hxyzw; exact hxyzw)⟩)
        · by_cases hxw : x = w
          · exact Or.inr (Or.inr ⟨hxw, (hadd_eq y z).mp
              (by rw [show x + y + z + w = (x + x) + (y + z) by rw [hxw]; abel,
                hchar2 x, zero_add] at hxyzw; exact hxyzw)⟩)
          · by_cases hyz : y = z
            · exact Or.inr (Or.inr ⟨(hadd_eq x w).mp
                (by rw [show x + y + z + w = (y + y) + (x + w) by rw [hyz]; abel,
                  hchar2 y, zero_add] at hxyzw; exact hxyzw), hyz⟩)
            · by_cases hyw : y = w
              · exact Or.inr (Or.inl ⟨(hadd_eq x z).mp
                  (by rw [show x + y + z + w = (y + y) + (x + z) by rw [hyw]; abel,
                    hchar2 y, zero_add] at hxyzw; exact hxyzw), hyw⟩)
              · by_cases hzw : z = w
                · exact Or.inl ⟨(hadd_eq x y).mp
                    (by rw [show x + y + z + w = (z + z) + (x + y) by rw [hzw]; abel,
                      hchar2 z, zero_add] at hxyzw; exact hxyzw), hzw⟩
                · exact absurd hfxyzw (hf x y z w hxy hxz hxw hyz hyw hzw hxyzw)
    simp only [A₀, B₁, B₂, B₃, off, Finset.mem_union, Finset.mem_image, Finset.mem_offDiag,
      Finset.mem_univ, true_and, Prod.mk.injEq]
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · by_cases hxz : x = z
      · subst hxz; exact Or.inl (Or.inl (Or.inl ⟨x, rfl, rfl, rfl, rfl⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨(x, z), hxz, rfl, rfl, rfl, rfl⟩))
    · by_cases hxy : x = y
      · subst hxy; exact Or.inl (Or.inl (Or.inl ⟨x, rfl, rfl, rfl, rfl⟩))
      · exact Or.inl (Or.inr ⟨(x, y), hxy, rfl, rfl, rfl, rfl⟩)
    · by_cases hxy : x = y
      · subst hxy; exact Or.inl (Or.inl (Or.inl ⟨x, rfl, rfl, rfl, rfl⟩))
      · exact Or.inr ⟨(x, y), hxy, rfl, rfl, rfl, rfl⟩
  have hVcard : (Finset.univ : Finset (Fin 4 → ZMod 2)).card = 16 := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]; norm_num
  have hoff_card : off.card = 240 := by rw [Finset.offDiag_card, hVcard]
  have hle1 : A₀.card ≤ 16 := Finset.card_image_le.trans (hVcard ▸ le_rfl)
  have hle2 : B₁.card ≤ 240 := Finset.card_image_le.trans (hoff_card ▸ le_rfl)
  have hle3 : B₂.card ≤ 240 := Finset.card_image_le.trans (hoff_card ▸ le_rfl)
  have hle4 : B₃.card ≤ 240 := Finset.card_image_le.trans (hoff_card ▸ le_rfl)
  exact (Finset.card_le_card hT_sub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_union_le _ _).trans (Nat.add_le_add
        ((Finset.card_union_le _ _).trans (Nat.add_le_add hle1 hle2)) hle3)) hle4))

private lemma int_quartic_ge (t : ℤ) : 4 * t ^ 2 - (if Even t then 0 else 3) ≤ t ^ 4 := by
  rcases le_or_gt (t ^ 2) 3 with hsmall | hbig
  · have h1 : -1 ≤ t := by nlinarith
    have h2 : t ≤ 1 := by nlinarith
    rcases (by omega : t = -1 ∨ t = 0 ∨ t = 1) with rfl | rfl | rfl <;> decide
  · have h0 : 0 ≤ t ^ 2 * (t ^ 2 - 4) := mul_nonneg (sq_nonneg t) (by omega)
    split_ifs <;> nlinarith

private lemma not_exists_perm_sum_four_ne_zero (f : Equiv.Perm (Fin 4 → ZMod 2))
    (hf : ∀ x y z w : Fin 4 → ZMod 2,
      x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
      x + y + z + w = 0 → f x + f y + f z + f w ≠ 0) : False := by
  let W : (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2) → ℤ :=
    fun a b ↦ ∑ x : Fin 4 → ZMod 2, sign2 (dot2 a x + dot2 b (f x))
  have hcardV : (Finset.univ : Finset (Fin 4 → ZMod 2)).card = 16 := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]; norm_num
  have hW00 : W 0 0 = 16 := by
    have : W 0 0 = ∑ _ : Fin 4 → ZMod 2, (1 : ℤ) :=
      Finset.sum_congr rfl fun x _ ↦ by simp [dot2_zero_left, sign2]
    rw [this, Finset.sum_const, hcardV]; norm_num
  have hWa0 : ∀ a, a ≠ 0 → W a 0 = 0 := fun a ha ↦ by
    have heq : W a 0 = ∑ x, sign2 (dot2 x a) :=
      Finset.sum_congr rfl fun x _ ↦ by rw [dot2_zero_left, add_zero, dot2_comm]
    rw [heq, sum_sign2_dot2 a]; simp [ha]
  have hW0b : ∀ b, b ≠ 0 → W 0 b = 0 := fun b hb ↦ by
    have heq : W 0 b = ∑ x, sign2 (dot2 (f x) b) :=
      Finset.sum_congr rfl fun x _ ↦ by rw [dot2_zero_left, zero_add, dot2_comm]
    rw [heq, Fintype.sum_bijective f f.bijective (fun x ↦ sign2 (dot2 (f x) b))
      (fun y ↦ sign2 (dot2 y b)) (fun _ ↦ rfl), sum_sign2_dot2 b]; simp [hb]
  have h4th_total : (∑ a : Fin 4 → ZMod 2, ∑ b : Fin 4 → ZMod 2, W a b ^ 4) ≤ 188416 := by
    have hexpand : ∀ a b, W a b ^ 4 = ∑ x, ∑ y, ∑ z, ∑ w,
        sign2 (dot2 a (x + y + z + w)) * sign2 (dot2 b (f x + f y + f z + f w)) := fun a b ↦ by
      rw [show W a b ^ 4 = W a b * W a b * W a b * W a b by ring]
      simp only [W, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
        Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
      rw [← sign2_add, ← sign2_add, ← sign2_add, ← sign2_add]
      congr 1; simp only [dot2_add_right]; ring
    simp_rw [hexpand]
    have hswap1 : ∀ a : Fin 4 → ZMod 2, (∑ b, ∑ x, ∑ y, ∑ z, ∑ w,
        sign2 (dot2 a (x + y + z + w)) * sign2 (dot2 b (f x + f y + f z + f w))) =
        ∑ x, ∑ y, ∑ z, ∑ w, sign2 (dot2 a (x + y + z + w)) *
          (∑ b, sign2 (dot2 b (f x + f y + f z + f w))) := fun a ↦ by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w _ ↦ (Finset.mul_sum _ _ _).symm
    simp_rw [hswap1]
    rw [Finset.sum_comm]
    have hswap2 : (∑ x, ∑ a, ∑ y, ∑ z, ∑ w,
        sign2 (dot2 a (x + y + z + w)) * (∑ b, sign2 (dot2 b (f x + f y + f z + f w)))) =
        ∑ x, ∑ y, ∑ z, ∑ w, (∑ a, sign2 (dot2 a (x + y + z + w))) *
          (∑ b, sign2 (dot2 b (f x + f y + f z + f w))) :=
      Finset.sum_congr rfl fun x _ ↦ by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w _ ↦ (Finset.sum_mul _ _ _).symm
    rw [hswap2]; simp_rw [sum_sign2_dot2]
    let T := Finset.univ.filter (fun p : (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2) ×
        (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2) ↦
      p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = 0 ∧ f p.1 + f p.2.1 + f p.2.2.1 + f p.2.2.2 = 0)
    have hT_eq : 256 * (T.card : ℤ) = ∑ x, ∑ y, ∑ z, ∑ w,
        (if x + y + z + w = 0 then (16 : ℤ) else 0) *
          (if f x + f y + f z + f w = 0 then (16 : ℤ) else 0) := by
      have hterm : ∀ x y z w : Fin 4 → ZMod 2,
          256 * (if x + y + z + w = 0 ∧ f x + f y + f z + f w = 0 then (1 : ℤ) else 0) =
            (if x + y + z + w = 0 then (16 : ℤ) else 0) *
              (if f x + f y + f z + f w = 0 then (16 : ℤ) else 0) := fun x y z w ↦ by
        by_cases h1 : x + y + z + w = 0 <;> by_cases h2 : f x + f y + f z + f w = 0 <;>
          simp [h1, h2]
      simp_rw [← hterm, ← Finset.mul_sum]
      congr 1
      rw [Finset.card_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Fintype.sum_prod_type]
    rw [← hT_eq]
    have hle : (T.card : ℤ) ≤ 736 := by exact_mod_cast card_degenerate_zero_sum_le f hf
    linarith
  have h4th_nz : (∑ b ∈ Finset.univ.erase (0 : Fin 4 → ZMod 2),
      ∑ a ∈ Finset.univ.erase (0 : Fin 4 → ZMod 2), W a b ^ 4) ≤ 122880 := by
    have hsplit_a : ∑ a, ∑ b, W a b ^ 4 = W 0 0 ^ 4 + (∑ a ∈ Finset.univ.erase 0, W a 0 ^ 4) +
        (∑ b ∈ Finset.univ.erase 0, W 0 b ^ 4) +
        ∑ b ∈ Finset.univ.erase 0, ∑ a ∈ Finset.univ.erase 0, W a b ^ 4 := by
      rw [Finset.sum_comm,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin 4 → ZMod 2))]
      have h0 : ∑ a, W a 0 ^ 4 = W 0 0 ^ 4 + ∑ a ∈ Finset.univ.erase 0, W a 0 ^ 4 :=
        (Finset.add_sum_erase Finset.univ (fun a ↦ W a 0 ^ 4) (Finset.mem_univ 0)).symm
      have hrest : (∑ b ∈ Finset.univ.erase 0, ∑ a, W a b ^ 4) =
          (∑ b ∈ Finset.univ.erase 0, W 0 b ^ 4) +
            ∑ b ∈ Finset.univ.erase 0, ∑ a ∈ Finset.univ.erase 0, W a b ^ 4 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun b _ ↦
          (Finset.add_sum_erase Finset.univ (fun a ↦ W a b ^ 4) (Finset.mem_univ 0)).symm
      rw [h0, hrest]; ring
    have ha0 : (∑ a ∈ Finset.univ.erase (0 : Fin 4 → ZMod 2), W a 0 ^ 4) = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by rw [hWa0 a (Finset.mem_erase.mp ha).1]; norm_num
    have h0b : (∑ b ∈ Finset.univ.erase (0 : Fin 4 → ZMod 2), W 0 b ^ 4) = 0 :=
      Finset.sum_eq_zero fun b hb ↦ by rw [hW0b b (Finset.mem_erase.mp hb).1]; norm_num
    rw [hsplit_a, hW00, ha0, h0b] at h4th_total; omega
  have hdiv4 : ∀ a b, (4 : ℤ) ∣ W a b := fun a b ↦ by
    have hsum_mod : (∑ x : Fin 4 → ZMod 2, (dot2 a x + dot2 b (f x))) = 0 := by
      rw [Finset.sum_add_distrib, sum_dot2_eq_zero a,
        Fintype.sum_bijective f f.bijective (fun x ↦ dot2 b (f x)) (fun y ↦ dot2 b y)
          (fun _ ↦ rfl), sum_dot2_eq_zero b, add_zero]
    have hW_eq : W a b = 16 - 2 * ∑ x, ((dot2 a x + dot2 b (f x)).val : ℤ) := by
      simp only [W, sign2_eq_sub, Finset.sum_sub_distrib, Finset.sum_const, hcardV, nsmul_eq_mul,
        mul_one, ← Finset.mul_sum]; norm_num
    have hcast : ((∑ x, ((dot2 a x + dot2 b (f x)).val : ℤ) : ℤ) : ZMod 2) = 0 := by
      simpa using hsum_mod
    have hdvd2 : (2 : ℤ) ∣ ∑ x, ((dot2 a x + dot2 b (f x)).val : ℤ) := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hcast; norm_num at this; exact this
    obtain ⟨k, hk⟩ := hdvd2
    exact ⟨4 - k, by rw [hW_eq, hk]; ring⟩
  have hrow_ge : ∀ b : Fin 4 → ZMod 2, b ≠ 0 →
      (10240 : ℤ) ≤ ∑ a ∈ Finset.univ.erase 0, W a b ^ 4 := fun b hb ↦ by
    let m : (Fin 4 → ZMod 2) → ℤ := fun a ↦ W a b / 4
    have hm_mul : ∀ a, 4 * m a = W a b := fun a ↦ Int.mul_ediv_cancel' (hdiv4 a b)
    have hm0 : m 0 = 0 := by simp [m, hW0b b hb]
    have hparseval : (∑ a ∈ Finset.univ.erase 0, m a ^ 2) = 16 := by
      have hW2 : (∑ a, W a b ^ 2) = 256 := by
        have hex : ∀ a, W a b ^ 2 =
            ∑ x, ∑ y, sign2 (dot2 b (f x) + dot2 b (f y)) * sign2 (dot2 a (x + y)) := fun a ↦ by
          rw [sq]; simp only [W, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          rw [← sign2_add, ← sign2_add]; congr 1; simp only [dot2_add_right]; ring
        simp_rw [hex]; rw [Finset.sum_comm]
        have hswap : (∑ x, ∑ a, ∑ y, sign2 (dot2 b (f x) + dot2 b (f y)) * sign2 (dot2 a (x + y))) =
            ∑ x, ∑ y, sign2 (dot2 b (f x) + dot2 b (f y)) * ∑ a, sign2 (dot2 a (x + y)) :=
          Finset.sum_congr rfl fun x _ ↦ by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum _ _ _).symm
        rw [hswap]; simp_rw [sum_sign2_dot2]
        have hinner : ∀ x : Fin 4 → ZMod 2, (∑ y, sign2 (dot2 b (f x) + dot2 b (f y)) *
            if x + y = 0 then (16 : ℤ) else 0) = 16 := fun x ↦ by
          have huniq : ∀ y ∈ (Finset.univ : Finset (Fin 4 → ZMod 2)), y ≠ x →
              sign2 (dot2 b (f x) + dot2 b (f y)) * (if x + y = 0 then (16 : ℤ) else 0) = 0 :=
            fun y _ hyx ↦ by
              have hne0 : x + y ≠ 0 := fun h0 ↦ hyx <| by
                ext i; have hi := congrFun h0 i
                rcases zmod2_cases' (x i) with hx | hx <;>
                  rcases zmod2_cases' (y i) with hy | hy <;>
                  simp_all
              simp [hne0]
          rw [Finset.sum_eq_single x huniq (fun h ↦ absurd (Finset.mem_univ x) h)]
          have hxx : x + x = 0 := by
            ext i
            rcases zmod2_cases' (x i) with h | h <;>
              simp only [Pi.add_apply, Pi.zero_apply, h] <;> rfl
          have hbxx : dot2 b (f x) + dot2 b (f x) = 0 := by
            rcases zmod2_cases' (dot2 b (f x)) with h | h <;> simp only [h] <;> decide
          simp [hxx, hbxx, sign2]
        simp_rw [hinner]; rw [Finset.sum_const, hcardV]; norm_num
      have h16 : 16 * (∑ a, m a ^ 2) = 256 := calc
        16 * (∑ a, m a ^ 2) = ∑ a, (4 * m a) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
        _ = ∑ a, W a b ^ 2 := Finset.sum_congr rfl fun a _ ↦ by rw [hm_mul a]
        _ = 256 := hW2
      have hsplit : (∑ a, m a ^ 2) = m 0 ^ 2 + ∑ a ∈ Finset.univ.erase 0, m a ^ 2 :=
        (Finset.add_sum_erase Finset.univ (fun a ↦ m a ^ 2) (Finset.mem_univ 0)).symm
      rw [hsplit, hm0] at h16; omega
    have hcoset : ∀ u v, Even (m u + m v + m (u + v)) := fun u v ↦ by
      let H := Finset.univ.filter (fun x : Fin 4 → ZMod 2 ↦ dot2 u x = 0 ∧ dot2 v x = 0)
      let φ : (Fin 4 → ZMod 2) →ₗ[ZMod 2] (ZMod 2 × ZMod 2) :=
        { toFun := fun x ↦ (dot2 u x, dot2 v x)
          map_add' := fun x y ↦ Prod.ext (dot2_add_right u x y) (dot2_add_right v x y)
          map_smul' := fun c x ↦ by
            rcases zmod2_cases' c with rfl | rfl <;> ext <;> simp [dot2] }
      have hHker : H.card = Nat.card (LinearMap.ker φ) := by
        rw [← Fintype.card_coe H, ← Nat.card_eq_fintype_card]
        refine Nat.card_congr ⟨fun x ↦ ⟨x.1, Prod.ext (Finset.mem_filter.mp x.2).2.1
          (Finset.mem_filter.mp x.2).2.2⟩,
          fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            congrArg Prod.fst (LinearMap.mem_ker.mp x.2),
            congrArg Prod.snd (LinearMap.mem_ker.mp x.2)⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      have hrn := LinearMap.finrank_range_add_finrank_ker φ
      have hrange : Module.finrank (ZMod 2) (LinearMap.range φ) ≤ 2 := by
        simpa [Module.finrank_prod, Module.finrank_self] using
          Submodule.finrank_le (LinearMap.range φ)
      have hV4 : Module.finrank (ZMod 2) (Fin 4 → ZMod 2) = 4 := by simp
      have hker2 : 2 ≤ Module.finrank (ZMod 2) (LinearMap.ker φ) := by omega
      have hH_card :
          Nat.card (LinearMap.ker φ) = 2 ^ Module.finrank (ZMod 2) (LinearMap.ker φ) := by
        rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
      have hdvdH : 2 ∣ H.card := by rw [hHker, hH_card]; exact dvd_pow_self 2 (by omega)
      have hWsum : W 0 b + W u b + W v b + W (u + v) b = 4 * ∑ x ∈ H, sign2 (dot2 b (f x)) := by
        have hcomb : ∀ x : Fin 4 → ZMod 2,
            sign2 (dot2 b (f x)) * (1 + sign2 (dot2 u x) + sign2 (dot2 v x) +
              sign2 (dot2 (u + v) x)) = if x ∈ H then 4 * sign2 (dot2 b (f x)) else 0 := fun x ↦ by
          rw [dot2_add_left, sign2_add]
          rcases zmod2_cases' (dot2 u x) with hu0 | hu0 <;>
            rcases zmod2_cases' (dot2 v x) with hv0 | hv0
          · have hxH : x ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0, hv0⟩
            simp [hxH, hu0, hv0, sign2]
          all_goals
            have hxH : x ∉ H := by simp [H, hu0, hv0]
            simp [hxH, hu0, hv0, sign2]
        calc W 0 b + W u b + W v b + W (u + v) b
            = ∑ x, (sign2 (dot2 0 x + dot2 b (f x)) + sign2 (dot2 u x + dot2 b (f x)) +
                sign2 (dot2 v x + dot2 b (f x)) + sign2 (dot2 (u + v) x + dot2 b (f x))) := by
              simp only [W, Finset.sum_add_distrib]
          _ = ∑ x, sign2 (dot2 b (f x)) * (1 + sign2 (dot2 u x) + sign2 (dot2 v x) +
                sign2 (dot2 (u + v) x)) := Finset.sum_congr rfl fun x _ ↦ by
              rw [dot2_zero_left, zero_add, sign2_add, sign2_add, sign2_add]; ring
          _ = ∑ x, (if x ∈ H then 4 * sign2 (dot2 b (f x)) else 0) :=
              Finset.sum_congr rfl fun x _ ↦ hcomb x
          _ = 4 * ∑ x ∈ H, sign2 (dot2 b (f x)) := by
              rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
      obtain ⟨k, hk⟩ := hdvdH
      have heven_H : Even (∑ x ∈ H, sign2 (dot2 b (f x))) := by
        have heq : (∑ x ∈ H, sign2 (dot2 b (f x))) =
            (H.card : ℤ) - 2 * ∑ x ∈ H, ((dot2 b (f x)).val : ℤ) := by
          simp only [sign2_eq_sub, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
            mul_one, ← Finset.mul_sum]
        rw [heq, hk]; exact ⟨k - ∑ x ∈ H, ((dot2 b (f x)).val : ℤ), by push_cast; ring⟩
      obtain ⟨r, hr⟩ := heven_H
      have h4eq : 4 * (m u + m v + m (u + v)) = 4 * (2 * r) := calc
        4 * (m u + m v + m (u + v)) = W 0 b + W u b + W v b + W (u + v) b := by
          rw [hW0b b hb, zero_add, mul_add, mul_add, hm_mul u, hm_mul v, hm_mul (u + v)]
        _ = 4 * ∑ x ∈ H, sign2 (dot2 b (f x)) := hWsum
        _ = 4 * (2 * r) := by rw [hr]; ring
      exact ⟨r, by omega⟩
    let O := Finset.univ.filter (fun a : Fin 4 → ZMod 2 ↦ Odd (m a))
    have hO_card : O.card ≤ 8 := by
      by_cases hOne : O.Nonempty
      · obtain ⟨u, huO⟩ := hOne
        have hdisj : Disjoint O (O.image (fun v ↦ u + v)) :=
          Finset.disjoint_left.mpr fun x hxO hIm ↦ by
            obtain ⟨v, hvO, rfl⟩ := Finset.mem_image.mp hIm
            rcases hcoset u v with ⟨r, hr⟩
            rcases (Finset.mem_filter.mp huO).2 with ⟨k₁, hk₁⟩
            rcases (Finset.mem_filter.mp hvO).2 with ⟨k₂, hk₂⟩
            rcases (Finset.mem_filter.mp hxO).2 with ⟨k₃, hk₃⟩; omega
        have hsum_le :
            (O ∪ O.image (fun v ↦ u + v)).card ≤ (Finset.univ : Finset (Fin 4 → ZMod 2)).card :=
          Finset.card_le_univ _
        rw [Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (fun _ _ h ↦ add_left_cancel h), hcardV] at hsum_le
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hOne]; simp
    have h4_sum : (40 : ℤ) ≤ ∑ a ∈ Finset.univ.erase 0, m a ^ 4 := by
      have hsum_le : ∑ a ∈ Finset.univ.erase 0,
          (4 * m a ^ 2 - (if Even (m a) then (0 : ℤ) else 3)) ≤
          ∑ a ∈ Finset.univ.erase 0, m a ^ 4 := Finset.sum_le_sum fun a _ ↦ int_quartic_ge (m a)
      have hO_sub : O ⊆ Finset.univ.erase 0 := fun a ha ↦ Finset.mem_erase.mpr
        ⟨fun h0 ↦ absurd (h0 ▸ (Finset.mem_filter.mp ha).2) (by simp [hm0]), Finset.mem_univ a⟩
      have hodd_sum : (∑ a ∈ Finset.univ.erase 0, if Even (m a) then (0 : ℤ) else 3) =
          3 * (O.card : ℤ) := by
        have hite : ∀ a, (if Even (m a) then (0 : ℤ) else 3) = if a ∈ O then 3 else 0 := fun a ↦ by
          by_cases hev : Even (m a)
          · have haO : a ∉ O := fun h ↦ Int.not_even_iff_odd.mpr (Finset.mem_filter.mp h).2 hev
            simp [hev, haO]
          · have haO : a ∈ O :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ a, Int.not_even_iff_odd.mp hev⟩
            simp [hev, haO]
        simp_rw [hite, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hO_sub, Finset.sum_const,
          nsmul_eq_mul, mul_comm]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hparseval, hodd_sum] at hsum_le; omega
    calc (10240 : ℤ) ≤ 256 * ∑ a ∈ Finset.univ.erase 0, m a ^ 4 := by omega
      _ = ∑ a ∈ Finset.univ.erase 0, (4 * m a) ^ 4 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
      _ = ∑ a ∈ Finset.univ.erase 0, W a b ^ 4 := Finset.sum_congr rfl fun a _ ↦ by rw [hm_mul a]
  have h15 : (∑ _ ∈ Finset.univ.erase (0 : Fin 4 → ZMod 2), (10240 : ℤ)) = 153600 := by
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0), hcardV]; norm_num
  have htotal_ge : (153600 : ℤ) ≤
      ∑ b ∈ Finset.univ.erase 0, ∑ a ∈ Finset.univ.erase 0, W a b ^ 4 :=
    h15 ▸ Finset.sum_le_sum fun b hb ↦ hrow_ge b (Finset.mem_erase.mp hb).1
  omega

/-- **Section 5.2 (line 535)**: there does not exist a pair of half-dimension-orthogoval
$\mathrm{AG}(4, \mathbb{F}_2)$ spaces on `Fin 4 → ZMod 2` (proved via Walsh 4th moments). -/
theorem not_exists_pair_isHalfDimOrthogoval_ag_four_zmod_two :
    ¬ ∃ S₁ S₂ : AffineSpaceOn (ZMod 2) (2 * 2) (Fin 4 → ZMod 2), S₁.IsHalfDimOrthogoval S₂ := by
  rintro ⟨S₁, S₂, hhalf⟩
  obtain ⟨e₁, rfl⟩ := S₁.exists_equiv; obtain ⟨e₂, rfl⟩ := S₂.exists_equiv
  have hhalf' : (AffineSpaceOn.std (ZMod 2) (2 * 2)).IsHalfDimOrthogoval
      ((e₂.trans e₁.symm) • AffineSpaceOn.std (ZMod 2) (2 * 2)) := by
    rw [AffineSpaceOn.smul_std]
    simpa [AffineSpaceOn.std_def, AffineSpaceOn.map_ofEquiv] using
      (AffineSpaceOn.isHalfDimOrthogoval_map_iff e₁.symm).mpr hhalf
  let f : Equiv.Perm (Fin 4 → ZMod 2) := e₂.trans e₁.symm
  refine not_exists_perm_sum_four_ne_zero f ?_
  intro x y z w hxy hxz hxw hyz hyw hzw hsum hfsum
  have hchar2 : ∀ a : Fin 4 → ZMod 2, -a = a := fun a ↦ by
    ext i; rcases zmod2_cases' (a i) with h | h <;> simp only [Pi.neg_apply, h] <;> decide
  have hmem_plane : ∀ x' y' z' w' : Fin 4 → ZMod 2,
      x' ≠ y' → x' ≠ z' → x' ≠ w' → y' ≠ z' → y' ≠ w' → z' ≠ w' → x' + y' + z' + w' = 0 →
      ∃ U ∈ (AffineSpaceOn.std (ZMod 2) (2 * 2)).subspaces 2,
        ({x', y', z', w'} : Set (Fin 4 → ZMod 2)) ⊆ U :=
    fun x' y' z' w' h1 h2 h3 h4 h5 h6 hsum' ↦ by
      let u := y' - x'; let v := z' - x'
      have hu0 : u ≠ 0 := sub_ne_zero.mpr h1.symm
      have hv0 : v ≠ 0 := sub_ne_zero.mpr h2.symm
      have huv : u ≠ v := fun heq ↦ h4 (add_right_cancel
        (by simpa [u, v, sub_eq_add_neg, hchar2] using heq : y' + x' = z' + x'))
      have hli : LinearIndependent (ZMod 2) ![u, v] := by
        rw [linearIndependent_fin2]; refine ⟨hv0, fun a ha ↦ ?_⟩
        rcases zmod2_cases' a with rfl | rfl
        · rw [zero_smul] at ha; exact hu0 ha.symm
        · rw [one_smul] at ha; exact huv ha.symm
      let W := AffineSubspace.mk' x' (Submodule.span (ZMod 2) (Set.range ![u, v]))
      have hw_dir : w' - x' = u + v := by
        have hw' : w' = -(x' + y' + z') := eq_neg_of_add_eq_zero_right hsum'
        rw [hchar2] at hw'; rw [hw']; simp only [u, v]
        ext i; have hi : x' i + x' i = 0 := by
          rcases zmod2_cases' (x' i) with h | h <;> simp only [h] <;> decide
        calc x' i + y' i + z' i - x' i = (y' i - x' i) + (z' i - x' i) + (x' i + x' i) := by ring
          _ = (y' i - x' i) + (z' i - x' i) := by rw [hi, add_zero]
      refine ⟨W, ?_, ?_⟩
      · rw [AffineSpaceOn.subspaces_std, mem_stdAffineFlatsOfDim_iff]
        exact ⟨W, ⟨x', AffineSubspace.self_mem_mk' _ _⟩,
          by rw [AffineSubspace.direction_mk', finrank_span_eq_card hli, Fintype.card_fin], rfl⟩
      · rintro p (rfl | rfl | rfl | rfl)
        · exact AffineSubspace.self_mem_mk' _ _
        · rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
          exact Submodule.subset_span ⟨0, rfl⟩
        · rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
          exact Submodule.subset_span ⟨1, rfl⟩
        · rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, hw_dir]
          exact Submodule.add_mem _ (Submodule.subset_span ⟨0, rfl⟩)
            (Submodule.subset_span ⟨1, rfl⟩)
  obtain ⟨U₁, hU₁, hsub₁⟩ := hmem_plane (f x) (f y) (f z) (f w) (f.injective.ne hxy)
    (f.injective.ne hxz) (f.injective.ne hxw) (f.injective.ne hyz) (f.injective.ne hyw)
    (f.injective.ne hzw) hfsum
  obtain ⟨U₀, hU₀, hsub₀⟩ := hmem_plane x y z w hxy hxz hxw hyz hyw hzw hsum
  have hU₂ : f '' U₀ ∈ (f • AffineSpaceOn.std (ZMod 2) (2 * 2)).subspaces 2 := by
    rw [AffineSpaceOn.subspaces_smul]; exact ⟨U₀, hU₀, rfl⟩
  have hsub₂ : ({f x, f y, f z, f w} : Set (Fin 4 → ZMod 2)) ⊆ f '' U₀ := by
    simpa [Set.image_insert_eq] using Set.image_mono (f := f) hsub₀
  have hle := (Set.ncard_le_ncard (Set.subset_inter hsub₁ hsub₂) (hhalf' _ hU₁ _ hU₂).1).trans
    (hhalf' _ hU₁ _ hU₂).2
  have h4 : ({f x, f y, f z, f w} : Set (Fin 4 → ZMod 2)).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem (by simp [f.injective.ne hxy, f.injective.ne hxz,
      f.injective.ne hxw]), Set.ncard_insert_of_notMem (by simp [f.injective.ne hyz,
      f.injective.ne hyw]), Set.ncard_pair (f.injective.ne hzw)]
  omega

/-- For **every** division ring `F` of cardinality `2` and **every** point set `X`, there does not
exist a pair of half-dimension-orthogoval `AG(4, F)` spaces on `X`. -/
theorem not_exists_pair_isHalfDimOrthogoval_ag_four_f2 {F : Type*} [DivisionRing F]
    (hF : Nat.card F = 2) (X : Type*) :
    ¬ ∃ S₁ S₂ : AffineSpaceOn F (2 * 2) X, S₁.IsHalfDimOrthogoval S₂ := by
  rintro ⟨S₁, S₂, hhalf⟩
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype F := Fintype.ofFinite F
  have hF_card : Fintype.card F = 2 := by simpa [Nat.card_eq_fintype_card] using hF
  classical
  have huniv : ({(0 : F), 1} : Finset F) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_pair zero_ne_one, hF_card])
  have h01 : ∀ a : F, a = 0 ∨ a = 1 := fun a ↦ by
    have : a ∈ ({(0 : F), 1} : Finset F) := huniv.symm ▸ Finset.mem_univ a
    simpa only [Finset.mem_insert, Finset.mem_singleton] using this
  have h11 : (1 : F) + 1 = 0 := (h01 (1 + 1)).resolve_right fun h ↦
    one_ne_zero (add_left_cancel (h.trans (add_zero (1 : F)).symm))
  let σ : F ≃+* ZMod 2 :=
    { toFun := fun a ↦ if a = 0 then 0 else 1
      invFun := fun t ↦ if t = 0 then 0 else 1
      left_inv := fun a ↦ by rcases h01 a with rfl | rfl <;> simp
      right_inv := fun t ↦ by rcases zmod2_cases' t with rfl | rfl <;> simp
      map_mul' := fun a b ↦ by rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl <;> simp
      map_add' := fun a b ↦ by
        rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl <;> simp only [add_zero,
          zero_add, h11, ↓reduceIte, one_ne_zero]; decide }
  let S₁' := AffineSpaceOn.equivRingEquiv σ S₁
  let S₂' := AffineSpaceOn.equivRingEquiv σ S₂
  have hhalf' : S₁'.IsHalfDimOrthogoval S₂' := fun U₁ hU₁ U₂ hU₂ ↦ by
    rw [AffineSpaceOn.subspaces_equivRingEquiv] at hU₁ hU₂; exact hhalf U₁ hU₁ U₂ hU₂
  obtain ⟨e, _⟩ := S₁'.exists_equiv
  exact not_exists_pair_isHalfDimOrthogoval_ag_four_zmod_two
    ⟨S₁'.map e.symm, S₂'.map e.symm, (AffineSpaceOn.isHalfDimOrthogoval_map_iff e.symm).mpr hhalf'⟩

/-- Specialization of `not_exists_pair_isHalfDimOrthogoval_ag_four_f2` to `GaloisField 2 1`. -/
theorem not_exists_pair_isHalfDimOrthogoval_ag_four_galoisField (X : Type*) :
    ¬ ∃ S₁ S₂ : AffineSpaceOn (GaloisField 2 1) (2 * 2) X, S₁.IsHalfDimOrthogoval S₂ :=
  not_exists_pair_isHalfDimOrthogoval_ag_four_f2 (by rw [GaloisField.card 2 1 one_ne_zero, pow_one])
    X

end HalfDimOrthogoval

end Papers.arxiv_2403_12860

end
