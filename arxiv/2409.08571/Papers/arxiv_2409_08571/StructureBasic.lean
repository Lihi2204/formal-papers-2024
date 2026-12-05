module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashun Kumar, Geetha Venkataraman,
   "Conjugacy classes of completely reducible cube-free solvable p'-subgroups of GL(2, q)",
   arXiv:2409.08571, https://arxiv.org/abs/2409.08571, DOI:
   https://doi.org/10.1142/s0219498825502597. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Nilpotent
public import Papers.arxiv_2409_08571.Defs
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ScalarUnipotent
public import TauCeti.RingTheory.Norm.Units

import PaperLib.GroupTheory.Finite.Hall.Solvable
import PaperLib.RepresentationTheory.Character.GroupDeterminant.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Semisimple $p'$-Elements and Reducible Cube-Free Structure in $\mathrm{GL}(2, q)$

This module collects the semisimple, non-split-torus, and abelian cube-free structure lemmas
underlying Lemma 1 (`strctre_of_cbe_fre_sbgrps_of_GL`) of Kumar–Venkataraman
(`arXiv:2409.08571`):

- Every $p'$-element of $\mathrm{GL}(2, q)$ avoids non-scalar Jordan normal forms.
- Every element $g = \mathrm{hom}(x) b \in S(2, q) b$ satisfies $g^2 = N_{E/F}(x) I$, so every
  cyclic primitive subgroup of $N(2, q)$ lies inside $S(2, q)$.
- Every reducible $p'$-subgroup of $\mathrm{GL}(2, q)$ conjugates into $D(2, q)$, and every
  finite abelian cube-free group of exponent dividing $N \ge 1$ is isomorphic to
  $\mathbb{Z}_l \times \mathbb{Z}_s$ with $l \mid N$ and $s \mid N$.
- Every finite nilpotent group of cube-free order is commutative.

## Main declarations

- `ringChar_dvd_orderOf_jordanGL_one`, `not_isConj_jordanGL_one_of_coprime`: Jordan blocks have
  order divisible by the field characteristic.
- `mul_pow_natCard_eq_algebraMap_norm`, `nonSplitCoset_sq`,
  `isCyclic_iff_le_nonSplitTorus_of_isPrimitive`: norm-square identity on $S(2, q) b$ and
  cyclicity-containment equivalence for primitive subgroups of $N(2, q)$.
- `exists_conj_le_diagonalTorus_of_isReducible`, `exists_mulEquiv_zmod_prod_of_cubefree`,
  `exists_mulEquiv_zmod_prod_of_le_diagonalTorus`: diagonalization and $\mathbb{Z}_l \times
  \mathbb{Z}_s$ decomposition for reducible cube-free $p'$-subgroups.
- `isMulCommutative_of_isNilpotent_of_cubefree`, `index_subgroup_of_mem_coset_le_normal`:
  commutativity of cube-free finite nilpotent groups and index-two subgroup intersection helper.

## Source correspondence

- `main.tex` (`arXiv:2409.08571`, Section 1, lines 207--226):
  part (a) and preparatory steps for parts (b) and (c) of Lemma
  `\label{strctre_of_cbe_fre_sbgrps_of_GL}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_08571

open Matrix MulAction
open scoped Pointwise

/-! ### Semisimple $p'$-elements and Frobenius-norm squares in $N(2, q)$ -/

section SemisimpleAndNonSplit

private lemma jordanGL_one_pow {R : Type*} [CommRing R] (a : Rˣ) (n : ℕ) :
    ((TauCeti.jordanGL a (1 : R) ^ n : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      !![(a : R) ^ n, (n : R) * (a : R) ^ (n - 1); 0, (a : R) ^ n] := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, Units.val_mul, ih, TauCeti.coe_jordanGL]
    ext i j
    fin_cases i <;> fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one]
      cases n with
      | zero => simp
      | succ k => simp [pow_succ]; ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ]

/-- The order of a non-scalar Jordan element `jordanGL a 1` over a finite field is divisible by
the characteristic `ringChar F`. -/
theorem ringChar_dvd_orderOf_jordanGL_one {F : Type*} [Field F] [Finite F] (a : Fˣ) :
    ringChar F ∣ orderOf (TauCeti.jordanGL a (1 : F)) := by
  have hpos : 0 < orderOf (TauCeti.jordanGL a (1 : F)) :=
    (isOfFinOrder_of_finite (TauCeti.jordanGL a (1 : F))).orderOf_pos
  have hpow : TauCeti.jordanGL a (1 : F) ^ orderOf (TauCeti.jordanGL a (1 : F)) = 1 :=
    pow_orderOf_eq_one _
  have hmat := congrArg (fun g : GL (Fin 2) F ↦ (g : Matrix (Fin 2) (Fin 2) F) 0 1) hpow
  rw [jordanGL_one_pow] at hmat
  have h01 : ((orderOf (TauCeti.jordanGL a (1 : F)) : F) *
      (a : F) ^ (orderOf (TauCeti.jordanGL a (1 : F)) - 1)) = 0 := by
    simpa using hmat
  have hne : (a : F) ^ (orderOf (TauCeti.jordanGL a (1 : F)) - 1) ≠ 0 :=
    pow_ne_zero _ a.ne_zero
  have hcast : ((orderOf (TauCeti.jordanGL a (1 : F)) : F)) = 0 :=
    (mul_eq_zero.mp h01).resolve_right hne
  exact (CharP.cast_eq_zero_iff F (ringChar F) _).mp hcast

/-- No element of a $p'$-subgroup $K \le \mathrm{GL}(2, q)$ is conjugate to `jordanGL a 1`. -/
theorem not_isConj_jordanGL_one_of_coprime {F : Type*} [Field F] [Finite F]
    {K : Subgroup (GL (Fin 2) F)} (hcop : (ringChar F).Coprime (Nat.card K))
    {g : GL (Fin 2) F} (hg : g ∈ K) (a : Fˣ) :
    ¬ IsConj g (TauCeti.jordanGL a (1 : F)) := by
  intro hconj
  have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  obtain ⟨c, hc⟩ := isConj_iff.mp hconj
  have hord : orderOf g = orderOf (TauCeti.jordanGL a (1 : F)) := by
    rw [← hc]
    exact ((MulAut.conj c).orderOf_eq g).symm
  have hdvd1 : ringChar F ∣ orderOf g := hord ▸ ringChar_dvd_orderOf_jordanGL_one a
  have hdvd2 : orderOf g ∣ Nat.card K := by
    have : orderOf (⟨g, hg⟩ : K) ∣ Nat.card K := orderOf_dvd_natCard _
    simpa [Subgroup.orderOf_mk] using this
  have hdiv : ringChar F ∣ Nat.card K := hdvd1.trans hdvd2
  exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdiv)

private noncomputable def frobeniusAlgEquiv (F E : Type*) [Field F] [Finite F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] : E ≃ₐ[F] E :=
  let _ := Fintype.ofFinite F
  have _ : Finite E :=
    Finite.of_equiv (Fin 2 → F) (TauCeti.nonSplitTorusBasis F E).equivFun.toEquiv.symm
  AlgEquiv.ofBijective (FiniteField.frobeniusAlgHom F E)
    ⟨(FiniteField.frobeniusAlgHom F E).injective,
      Finite.injective_iff_surjective.mp (FiniteField.frobeniusAlgHom F E).injective⟩

private lemma frobeniusAlgEquiv_apply {F E : Type*} [Field F] [Finite F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] (x : E) :
    frobeniusAlgEquiv F E x = x ^ Nat.card F := by
  let _ := Fintype.ofFinite F
  change FiniteField.frobeniusAlgHom F E x = x ^ Nat.card F
  rw [FiniteField.coe_frobeniusAlgHom, Nat.card_eq_fintype_card]

private lemma frobeniusAlgEquiv_ne_one {F E : Type*} [Field F] [Finite F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    frobeniusAlgEquiv F E ≠ 1 := by
  intro h
  obtain ⟨θ, hθ⟩ := Algebra.IsQuadraticExtension.exists_notMem_range_algebraMap F E
  have hθq : θ ^ Nat.card F = θ := by
    simpa [frobeniusAlgEquiv_apply] using congrArg (fun φ : E ≃ₐ[F] E ↦ φ θ) h
  exact TauCeti.FiniteField.pow_natCard_ne hθ hθq

/-- In a quadratic extension $E / F$ of finite fields, $x \cdot x^q = \mathrm{algebraMap}(N(x))$. -/
theorem mul_pow_natCard_eq_algebraMap_norm {F E : Type*} [Field F] [Finite F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] (x : E) :
    x * x ^ Nat.card F = algebraMap F E (Algebra.norm F x) := by
  rw [← frobeniusAlgEquiv_apply]
  exact (Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul F E
    (frobeniusAlgEquiv_ne_one (F := F) (E := E)) x).symm

/-- Every element $g = \mathrm{hom}(x) b$ in the coset $S(2, q) b$ satisfies
$g^2 = N_{E/F}(x) I \in Z(\mathrm{GL}(2, q))$. -/
theorem nonSplitCoset_sq {F E : Type*} [Field F] [Finite F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] (x : Eˣ) :
    (TauCeti.GL2NonSplitTorusHom F E x * nonSplitTorusFrob F E) ^ 2 =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (TauCeti.Algebra.normUnits F x) := by
  rw [sq, ← TauCeti.GL2NonSplitTorus.gl2NonSplitTorusHom_map_algebraMap (E := E)]
  have heq : TauCeti.GL2NonSplitTorusHom F E x * nonSplitTorusFrob F E *
      (TauCeti.GL2NonSplitTorusHom F E x * nonSplitTorusFrob F E) =
      TauCeti.GL2NonSplitTorusHom F E x *
        (nonSplitTorusFrob F E * TauCeti.GL2NonSplitTorusHom F E x *
          nonSplitTorusFrob F E) := by
    group
  rw [heq, nonSplitTorusFrob_conj_hom, ← map_mul]
  congr 1
  ext
  simpa using mul_pow_natCard_eq_algebraMap_norm (F := F) (E := E) (x : E)

private lemma isImprimitive_of_sq_scalar_of_irreducible {F : Type*} [Field F]
    {g : GL (Fin 2) F} (hg_irr : Matrix.GeneralLinearGroup.IsIrreducibleGL2Subgroup
      (Subgroup.zpowers g))
    {c : Fˣ} (hsq : g ^ 2 = Matrix.GeneralLinearGroup.scalar (Fin 2) c) :
    IsImprimitiveGL2Subgroup (Subgroup.zpowers g) := by
  rw [isImprimitiveGL2Subgroup_iff]
  refine ⟨hg_irr, ?_⟩
  let v₁ : Fin 2 → F := ![1, 0]
  let v₂ : Fin 2 → F := g.1.mulVec v₁
  have hv₁0 : v₁ ≠ 0 := fun h ↦ one_ne_zero (congr_fun h 0)
  have hv₂_not_mem : v₂ ∉ Submodule.span F ({v₁} : Set (Fin 2 → F)) := by
    rw [Submodule.mem_span_singleton]
    rintro ⟨a, ha⟩
    apply hg_irr
    refine ⟨v₁, hv₁0, fun k hk ↦ ?_⟩
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hk
    have hmul : ∀ m : ℕ, (g ^ m).1.mulVec v₁ = (a ^ m) • v₁ := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', Units.val_mul, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul]
        change a ^ m • v₂ = a ^ (m + 1) • v₁
        rw [← ha, smul_smul, pow_succ', mul_comm]
    cases n with
    | ofNat m => exact ⟨a ^ m, hmul m⟩
    | negSucc m =>
      have ha0 : a ≠ 0 := by
        intro h0
        rw [h0, zero_smul] at ha
        have hzero : ((g⁻¹ * g).1.mulVec v₁) = 0 := by
          rw [Units.val_mul, ← Matrix.mulVec_mulVec]
          change g⁻¹.1.mulVec v₂ = 0
          rw [← ha, Matrix.mulVec_zero]
        rw [inv_mul_cancel, Units.val_one, Matrix.one_mulVec] at hzero
        exact hv₁0 hzero
      have hpos := hmul (m + 1)
      have hinv : ((g ^ Int.negSucc m : GL (Fin 2) F)).1.mulVec v₁ = (a⁻¹ ^ (m + 1)) • v₁ := by
        rw [zpow_negSucc]
        have heq : (g ^ (m + 1))⁻¹.1.mulVec ((a ^ (m + 1)) • v₁) = v₁ := by
          rw [← hpos, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel,
            Units.val_one, Matrix.one_mulVec]
        calc (g ^ (m + 1))⁻¹.1.mulVec v₁
            = (g ^ (m + 1))⁻¹.1.mulVec ((a⁻¹ ^ (m + 1)) • (a ^ (m + 1) • v₁)) := by
              rw [smul_smul, ← mul_pow, inv_mul_cancel₀ ha0, one_pow, one_smul]
          _ = (a⁻¹ ^ (m + 1)) • (g ^ (m + 1))⁻¹.1.mulVec (a ^ (m + 1) • v₁) := by
              rw [Matrix.mulVec_smul]
          _ = (a⁻¹ ^ (m + 1)) • v₁ := by rw [heq]
      exact ⟨a⁻¹ ^ (m + 1), hinv⟩
  have hv₂0 : v₂ ≠ 0 := fun h ↦ hv₂_not_mem (h ▸ Submodule.zero_mem _)
  let V₁ := Submodule.span F ({v₁} : Set (Fin 2 → F))
  let V₂ := Submodule.span F ({v₂} : Set (Fin 2 → F))
  have hdim1 : Module.finrank F V₁ = 1 := finrank_span_singleton hv₁0
  have hdim2 : Module.finrank F V₂ = 1 := finrank_span_singleton hv₂0
  have hdisj : Disjoint V₁ V₂ := by
    rw [disjoint_iff, eq_bot_iff]
    intro w hw
    rw [Submodule.mem_inf, Submodule.mem_span_singleton, Submodule.mem_span_singleton] at hw
    rcases hw with ⟨⟨r, rfl⟩, ⟨s, hs⟩⟩
    by_cases hs0 : s = 0
    · simp [hs0] at hs
      exact hs.symm
    · exfalso
      apply hv₂_not_mem
      rw [Submodule.mem_span_singleton]
      exact ⟨s⁻¹ * r, by rw [mul_smul, ← hs, smul_smul, inv_mul_cancel₀ hs0, one_smul]⟩
  have hcompl : IsCompl V₁ V₂ := by
    refine ⟨hdisj, ?_⟩
    rw [codisjoint_iff]
    apply Submodule.eq_top_of_finrank_eq
    have htop := Submodule.finrank_sup_add_finrank_inf_eq V₁ V₂
    rw [hdisj.eq_bot, finrank_bot, add_zero, hdim1, hdim2] at htop
    simpa [Module.finrank_fin_fun] using htop
  refine ⟨V₁, V₂, hdim1, hdim2, hcompl, fun k hk ↦ ?_⟩
  have hmap_span (v : Fin 2 → F) (M : Matrix (Fin 2) (Fin 2) F) :
      Submodule.map (Matrix.mulVecLin M) (Submodule.span F ({v} : Set (Fin 2 → F))) =
        Submodule.span F ({M.mulVec v} : Set (Fin 2 → F)) := by
    rw [Submodule.map_span, Set.image_singleton]
    rfl
  have hgV1 : Submodule.map (Matrix.mulVecLin g.1) V₁ = V₂ := by
    rw [hmap_span]
  have hgV2 : Submodule.map (Matrix.mulVecLin g.1) V₂ = V₁ := by
    rw [hmap_span]
    have hgv2 : g.1.mulVec v₂ = (c : F) • v₁ := by
      dsimp [v₂]
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← sq, hsq]
      ext i
      simp [Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply, v₁]
    rw [hgv2, Submodule.span_singleton_smul_eq c.isUnit]
  have hginvV1 : Submodule.map (Matrix.mulVecLin g⁻¹.1) V₁ = V₂ := by
    rw [← hgV2, ← Submodule.map_comp]
    have hcomp : (Matrix.mulVecLin g⁻¹.1).comp (Matrix.mulVecLin g.1) = LinearMap.id :=
      LinearMap.ext fun v ↦ by simp [Matrix.mulVec_mulVec]
    rw [hcomp, Submodule.map_id]
  have hginvV2 : Submodule.map (Matrix.mulVecLin g⁻¹.1) V₂ = V₁ := by
    rw [← hgV1, ← Submodule.map_comp]
    have hcomp : (Matrix.mulVecLin g⁻¹.1).comp (Matrix.mulVecLin g.1) = LinearMap.id :=
      LinearMap.ext fun v ↦ by simp [Matrix.mulVec_mulVec]
    rw [hcomp, Submodule.map_id]
  have hpow : ∀ n : ℕ,
      (Submodule.map (Matrix.mulVecLin (g ^ n).1) V₁ = V₁ ∧
        Submodule.map (Matrix.mulVecLin (g ^ n).1) V₂ = V₂) ∨
      (Submodule.map (Matrix.mulVecLin (g ^ n).1) V₁ = V₂ ∧
        Submodule.map (Matrix.mulVecLin (g ^ n).1) V₂ = V₁) := by
    intro n
    induction n with
    | zero => left; simp
    | succ n ih =>
      have hmul (W : Submodule F (Fin 2 → F)) :
          Submodule.map (Matrix.mulVecLin (g ^ (n + 1)).1) W =
            Submodule.map (Matrix.mulVecLin g.1)
              (Submodule.map (Matrix.mulVecLin (g ^ n).1) W) := by
        rw [pow_succ', ← Submodule.map_comp]
        congr 1
        ext v i
        simp [Units.val_mul]
      rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right
        rw [hmul V₁, hmul V₂, h1, h2]
        exact ⟨hgV1, hgV2⟩
      · left
        rw [hmul V₁, hmul V₂, h1, h2]
        exact ⟨hgV2, hgV1⟩
  have hpow_inv : ∀ n : ℕ,
      (Submodule.map (Matrix.mulVecLin (g⁻¹ ^ n).1) V₁ = V₁ ∧
        Submodule.map (Matrix.mulVecLin (g⁻¹ ^ n).1) V₂ = V₂) ∨
      (Submodule.map (Matrix.mulVecLin (g⁻¹ ^ n).1) V₁ = V₂ ∧
        Submodule.map (Matrix.mulVecLin (g⁻¹ ^ n).1) V₂ = V₁) := by
    intro n
    induction n with
    | zero => left; simp
    | succ n ih =>
      have hmul (W : Submodule F (Fin 2 → F)) :
          Submodule.map (Matrix.mulVecLin (g⁻¹ ^ (n + 1)).1) W =
            Submodule.map (Matrix.mulVecLin g⁻¹.1)
              (Submodule.map (Matrix.mulVecLin (g⁻¹ ^ n).1) W) := by
        rw [pow_succ', ← Submodule.map_comp]
        congr 1
        ext v i
        simp [Units.val_mul]
      rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right
        rw [hmul V₁, hmul V₂, h1, h2]
        exact ⟨hginvV1, hginvV2⟩
      · left
        rw [hmul V₁, hmul V₂, h1, h2]
        exact ⟨hginvV2, hginvV1⟩
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hk
  cases n with
  | ofNat m => simpa using hpow m
  | negSucc m => simpa [zpow_negSucc, ← inv_pow] using hpow_inv (m + 1)

/-- Any primitive subgroup $H \le N(2, q)$ that is cyclic must lie inside $S(2, q)$.
Equivalently, for primitive $H \le N(2, q)$, `IsCyclic H ↔ H ≤ TauCeti.GL2NonSplitTorus F E`. -/
theorem isCyclic_iff_le_nonSplitTorus_of_isPrimitive {F E : Type*} [Field F] [Finite F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {H : Subgroup (GL (Fin 2) F)}
    (hHN : H ≤ nonSplitTorusNormalizer F E) (hHprim : IsPrimitiveGL2Subgroup H) :
    IsCyclic H ↔ H ≤ TauCeti.GL2NonSplitTorus F E := by
  constructor
  · intro hcyc
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := H)
    have hgen : H = Subgroup.zpowers (g : GL (Fin 2) F) := by
      ext x
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := hg ⟨x, hx⟩
        exact ⟨n, congrArg Subtype.val hn⟩
      · rintro ⟨n, rfl⟩
        exact (H.zpow_mem g.2 n)
    have hnot : (g : GL (Fin 2) F) ∈ TauCeti.GL2NonSplitTorus F E := by
      by_contra hnotS
      have hcoset : (g : GL (Fin 2) F) * nonSplitTorusFrob F E ∈ TauCeti.GL2NonSplitTorus F E :=
        (mem_nonSplitTorusNormalizer_iff.mp (hHN g.2)).resolve_left hnotS
      obtain ⟨x, hx⟩ := inNonSplitCoset_iff_exists_hom.mp (inNonSplitCoset_iff.mpr hcoset)
      have hsq : (g : GL (Fin 2) F) ^ 2 =
          Matrix.GeneralLinearGroup.scalar (Fin 2) (TauCeti.Algebra.normUnits F x) := by
        rw [hx]
        exact nonSplitCoset_sq x
      have hHprim' := isPrimitiveGL2Subgroup_iff.mp hHprim
      have hirr : Matrix.GeneralLinearGroup.IsIrreducibleGL2Subgroup
          (Subgroup.zpowers (g : GL (Fin 2) F)) := by
        rw [← hgen]
        exact hHprim'.1
      have himp : IsImprimitiveGL2Subgroup H := by
        rw [hgen]
        exact isImprimitive_of_sq_scalar_of_irreducible hirr hsq
      exact hHprim'.2 himp
    intro x hx
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hgen ▸ hx)
    exact (TauCeti.GL2NonSplitTorus F E).zpow_mem hnot n
  · intro hHS
    have : Finite E :=
      Finite.of_equiv (Fin 2 → F) (TauCeti.nonSplitTorusBasis F E).equivFun.toEquiv.symm
    have : IsCyclic (TauCeti.GL2NonSplitTorus F E) :=
      (MulEquiv.isCyclic (TauCeti.GL2NonSplitTorus.unitsEquiv (F := F) (E := E)).symm).mpr
        inferInstance
    have hsub : IsCyclic ↥(H.subgroupOf (TauCeti.GL2NonSplitTorus F E)) := inferInstance
    exact (MulEquiv.isCyclic (Subgroup.subgroupOfEquivOfLe hHS).symm).mpr hsub

end SemisimpleAndNonSplit

/-! ### Part (a): Reducible $p'$-subgroups and cube-free abelian decomposition -/

section ReducibleStructure

/-- Every reducible $p'$-subgroup $K \le \mathrm{GL}(2, q)$ is conjugate in $\mathrm{GL}(2, q)$ to
a subgroup of the diagonal torus $D(2, q)$. -/
theorem exists_conj_le_diagonalTorus_of_isReducible {F : Type*} [Field F] [Finite F]
    {K : Subgroup (GL (Fin 2) F)}
    (hred : Matrix.GeneralLinearGroup.IsReducibleGL2Subgroup K)
    (hcop : (ringChar F).Coprime (Nat.card K)) :
    ∃ C : GL (Fin 2) F, MulAut.conj C • K ≤ TauCeti.diagonalTorus F 2 := by
  obtain ⟨C₁, hC₁⟩ :=
    (Matrix.GeneralLinearGroup.isReducibleGL2Subgroup_iff_exists_conj_upperTriangular K).mp hred
  let K₁ : Subgroup (GL (Fin 2) F) := MulAut.conj C₁⁻¹ • K
  have hK₁_borel : K₁ ≤ Matrix.GeneralLinearGroup.upperTriangularSubgroup F := by
    rintro g hg
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
      MulAut.conj_apply, inv_inv] at hg
    have hmem := hC₁ _ hg
    simpa [K₁, mul_assoc] using hmem
  have hcard_eq : Nat.card K₁ = Nat.card K :=
    Nat.card_congr
      ((MulDistribMulAction.toMulEquiv (GL (Fin 2) F)
        (MulAut.conj C₁⁻¹)).subgroupMap K).toEquiv.symm
  have hcop₁ : (ringChar F).Coprime (Nat.card K₁) := hcard_eq ▸ hcop
  have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  have hcard_ne_zero_F : (Nat.card K₁ : F) ≠ 0 := by
    intro hzero
    have hdiv : ringChar F ∣ Nat.card K₁ :=
      (CharP.cast_eq_zero_iff F (ringChar F) _).mp hzero
    exact hp.not_dvd_one (hcop₁.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdiv)
  let _ : Fintype K₁ := Fintype.ofFinite K₁
  let S : F := ∑ h : K₁, h.1.1 0 1 * (h.1.1 1 1)⁻¹
  let c : F := S / (Fintype.card K₁ : F)
  have hcard_fin_ne : (Fintype.card K₁ : F) ≠ 0 := by
    simpa [Nat.card_eq_fintype_card] using hcard_ne_zero_F
  let Umat : Matrix (Fin 2) (Fin 2) F := !![1, c; 0, 1]
  have hUdet : IsUnit Umat.det := by
    rw [Matrix.det_fin_two]
    simp [Umat]
  let U : GL (Fin 2) F := Matrix.GeneralLinearGroup.mk'' Umat hUdet
  have hUinv : (U⁻¹.1 : Matrix (Fin 2) (Fin 2) F) = !![1, -c; 0, 1] := by
    have hmul : !![1, -c; 0, 1] * Umat = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Umat, Matrix.mul_apply, Fin.sum_univ_two]
    have hUval : (U.1 : Matrix (Fin 2) (Fin 2) F) = Umat := rfl
    have hprod : (!![1, -c; 0, 1] * U.1) * U⁻¹.1 = 1 * U⁻¹.1 := by
      rw [hUval, hmul]
    simpa [Matrix.mul_assoc, ← Units.val_mul] using hprod.symm
  refine ⟨U⁻¹ * C₁⁻¹, ?_⟩
  intro g' hg'
  rw [map_mul, mul_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
    MulAut.conj_apply, inv_inv] at hg'
  let g : K₁ := ⟨U * g' * U⁻¹, hg'⟩
  have hg10 : g.1.1 1 0 = 0 := hK₁_borel g.2
  have hg11_ne : g.1.1 1 1 ≠ 0 := by
    intro h0
    have hdet : g.1.1.det = 0 := by
      simp [Matrix.det_fin_two, hg10, h0]
    exact g.1.det.ne_zero (by simpa [Matrix.GeneralLinearGroup.val_det_apply] using hdet)
  have hstep : ∀ h : K₁,
      (g * h).1.1 0 1 * ((g * h).1.1 1 1)⁻¹ =
        (g.1.1 0 0 * (g.1.1 1 1)⁻¹) * (h.1.1 0 1 * (h.1.1 1 1)⁻¹) +
          g.1.1 0 1 * (g.1.1 1 1)⁻¹ := by
    intro h
    have hh10 : h.1.1 1 0 = 0 := hK₁_borel h.2
    have hh11_ne : h.1.1 1 1 ≠ 0 := by
      intro h0
      have hdet : h.1.1.det = 0 := by
        simp [Matrix.det_fin_two, hh10, h0]
      exact h.1.det.ne_zero (by simpa [Matrix.GeneralLinearGroup.val_det_apply] using hdet)
    have h01 : (g * h).1.1 0 1 = g.1.1 0 0 * h.1.1 0 1 + g.1.1 0 1 * h.1.1 1 1 := by
      change (g.1.1 * h.1.1) 0 1 = _
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    have h11 : (g * h).1.1 1 1 = g.1.1 1 1 * h.1.1 1 1 := by
      change (g.1.1 * h.1.1) 1 1 = _
      simp [Matrix.mul_apply, Fin.sum_univ_two, hg10]
    rw [h01, h11, mul_inv]
    field_simp [hg11_ne, hh11_ne]
  have hsum : S = (g.1.1 0 0 * (g.1.1 1 1)⁻¹) * S +
      (Fintype.card K₁ : F) * (g.1.1 0 1 * (g.1.1 1 1)⁻¹) := by
    have hbij : ∑ h : K₁, (g * h).1.1 0 1 * ((g * h).1.1 1 1)⁻¹ = S :=
      Fintype.sum_bijective (fun h : K₁ ↦ g * h) (Group.mulLeft_bijective g) _ _ fun _ ↦ rfl
    calc S = ∑ h : K₁, (g * h).1.1 0 1 * ((g * h).1.1 1 1)⁻¹ := hbij.symm
      _ = ∑ h : K₁, ((g.1.1 0 0 * (g.1.1 1 1)⁻¹) * (h.1.1 0 1 * (h.1.1 1 1)⁻¹) +
            g.1.1 0 1 * (g.1.1 1 1)⁻¹) := Finset.sum_congr rfl fun h _ ↦ hstep h
      _ = (g.1.1 0 0 * (g.1.1 1 1)⁻¹) * S +
            (Fintype.card K₁ : F) * (g.1.1 0 1 * (g.1.1 1 1)⁻¹) := by
          simp [S, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  have hrel : c * g.1.1 1 1 = g.1.1 0 0 * c + g.1.1 0 1 := by
    have hS : S = (Fintype.card K₁ : F) * c := by
      dsimp [c]
      exact (mul_div_cancel₀ S hcard_fin_ne).symm
    rw [hS] at hsum
    have hdiff : (Fintype.card K₁ : F) * (c - (g.1.1 0 0 * (g.1.1 1 1)⁻¹) * c -
        g.1.1 0 1 * (g.1.1 1 1)⁻¹) = 0 := by
      linear_combination hsum
    have hzero : c - (g.1.1 0 0 * (g.1.1 1 1)⁻¹) * c - g.1.1 0 1 * (g.1.1 1 1)⁻¹ = 0 :=
      (mul_eq_zero.mp hdiff).resolve_left hcard_fin_ne
    have hmul : (c - (g.1.1 0 0 * (g.1.1 1 1)⁻¹) * c - g.1.1 0 1 * (g.1.1 1 1)⁻¹) *
        g.1.1 1 1 = 0 := by
      rw [hzero, zero_mul]
    rw [sub_mul, sub_mul, mul_assoc (g.1.1 0 0) (g.1.1 1 1)⁻¹ c,
      mul_assoc (g.1.1 0 0) ((g.1.1 1 1)⁻¹ * c) (g.1.1 1 1),
      mul_assoc (g.1.1 1 1)⁻¹ c (g.1.1 1 1), mul_comm c (g.1.1 1 1),
      ← mul_assoc (g.1.1 1 1)⁻¹ (g.1.1 1 1) c, inv_mul_cancel₀ hg11_ne, one_mul,
      mul_assoc _ (g.1.1 1 1)⁻¹ (g.1.1 1 1), inv_mul_cancel₀ hg11_ne, mul_one] at hmul
    rw [sub_sub, sub_eq_zero] at hmul
    rw [mul_comm, hmul]
  have hg'eq : g' = U⁻¹ * g.1 * U := by
    dsimp [g]
    group
  rw [TauCeti.mem_diagonalTorus_iff]
  intro i j hij
  have hg'mat : (g'.1 : Matrix (Fin 2) (Fin 2) F) =
      !![1, -c; 0, 1] * g.1.1 * !![1, c; 0, 1] := by
    rw [hg'eq, Units.val_mul, Units.val_mul, hUinv]
    rfl
  have hmul01 : (!![1, -c; 0, 1] * g.1.1 * !![1, c; 0, 1]) 0 1 =
      (g.1.1 0 0 * c + g.1.1 0 1) - c * g.1.1 1 1 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one,
      hg10, mul_zero, add_zero]
    ring
  have hmul10 : (!![1, -c; 0, 1] * g.1.1 * !![1, c; 0, 1]) 1 0 = 0 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one,
      hg10]
    ring
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · rw [hg'mat]
    change (!![1, -c; 0, 1] * g.1.1 * !![1, c; 0, 1]) 0 1 = 0
    rw [hmul01, ← hrel, sub_self]
  · rw [hg'mat]
    change (!![1, -c; 0, 1] * g.1.1 * !![1, c; 0, 1]) 1 0 = 0
    exact hmul10
  · exact absurd rfl hij

private def zmodMulEquivProd {a b : ℕ} (hcop : a.Coprime b) :
    Multiplicative (ZMod (a * b)) ≃* Multiplicative (ZMod a) × Multiplicative (ZMod b) where
  toFun x :=
    (Multiplicative.ofAdd ((ZMod.chineseRemainder hcop) (Multiplicative.toAdd x)).1,
      Multiplicative.ofAdd ((ZMod.chineseRemainder hcop) (Multiplicative.toAdd x)).2)
  invFun y :=
    Multiplicative.ofAdd ((ZMod.chineseRemainder hcop).symm
      (Multiplicative.toAdd y.1, Multiplicative.toAdd y.2))
  left_inv x := by simp
  right_inv y := by simp
  map_mul' x y := by simp

private noncomputable def zmodMulEquivOfIsCyclic {G : Type*} [Group G] [IsCyclic G] [Finite G]
    (n : ℕ) (hn : Nat.card G = n) : Multiplicative (ZMod n) ≃* G := by
  have hn_pos : 0 < n := hn ▸ Nat.card_pos
  have : NeZero n := ⟨hn_pos.ne'⟩
  let g : G := Classical.choose (IsCyclic.exists_ofOrder_eq_natCard (α := G))
  have hg : orderOf g = Nat.card G :=
    Classical.choose_spec (IsCyclic.exists_ofOrder_eq_natCard (α := G))
  have hgn : g ^ n = 1 := by
    rw [← hn, ← hg, pow_orderOf_eq_one]
  let φ : Multiplicative (ZMod n) →* G :=
    { toFun := fun x ↦ g ^ (Multiplicative.toAdd x).val
      map_one' := by simp
      map_mul' := fun x y ↦ by
        simp only [toAdd_mul, ZMod.val_add]
        rw [← pow_add]
        have hmod : g ^ (((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) % n) =
            g ^ ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) := by
          conv_rhs => rw [← Nat.div_add_mod ((Multiplicative.toAdd x).val +
            (Multiplicative.toAdd y).val) n]
          rw [pow_add, pow_mul, hgn, one_pow, one_mul]
        exact hmod }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro x hx
    have hpow : g ^ (Multiplicative.toAdd x).val = 1 := hx
    have hord : orderOf g = n := hg.trans hn
    have hdvd : n ∣ (Multiplicative.toAdd x).val := by
      have hdvd_ord : orderOf g ∣ (Multiplicative.toAdd x).val :=
        orderOf_dvd_iff_pow_eq_one.mpr hpow
      rwa [hord] at hdvd_ord
    have hlt : (Multiplicative.toAdd x).val < n := ZMod.val_lt (Multiplicative.toAdd x)
    have hval0 : (Multiplicative.toAdd x).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    have hadd0 : Multiplicative.toAdd x = 0 := (ZMod.val_eq_zero _).mp hval0
    exact Multiplicative.toAdd.injective (by simpa using hadd0)
  have hcard_eq : Nat.card (Multiplicative (ZMod n)) = Nat.card G := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, hn]
  have hbij : Function.Bijective φ :=
    (Nat.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard_eq⟩
  exact MulEquiv.ofBijective φ hbij

private lemma prime_pow_cubefree_structure {G : Type*} [Group G] {p N : ℕ} (hp : p.Prime)
    (_hG : IsPGroup p G) (hcard : Nat.card G ∣ p ^ 2) (_hN : 1 ≤ N)
    (hexp : ∀ x : G, x ^ N = 1) :
    ∃ l s : ℕ, 1 ≤ l ∧ 1 ≤ s ∧ l ∣ N ∧ s ∣ N ∧ l ∣ Nat.card G ∧ s ∣ Nat.card G ∧
      Nonempty (G ≃* Multiplicative (ZMod l) × Multiplicative (ZMod s)) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, _, hcard_eq⟩ := (Nat.dvd_prime_pow hp).mp hcard
  have hfin : Finite G :=
    Nat.finite_of_card_ne_zero (by rw [hcard_eq]; exact pow_ne_zero k hp.ne_zero)
  rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk1
  · have hk_zero : k = 0 := by omega
    subst hk_zero
    rw [pow_zero] at hcard_eq
    have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp hcard_eq).1
    refine ⟨1, 1, le_rfl, le_rfl, one_dvd N, one_dvd N, one_dvd _, one_dvd _, ⟨?_⟩⟩
    exact { toFun := fun _ ↦ (1, 1)
            invFun := fun _ ↦ 1
            left_inv := fun _ ↦ Subsingleton.elim _ _
            right_inv := fun _ ↦ Subsingleton.elim _ _
            map_mul' := fun _ _ ↦ rfl }
  · rw [pow_one] at hcard_eq
    have : IsCyclic G := isCyclic_of_prime_card hcard_eq
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
    have hpN : p ∣ N := by
      rw [← hcard_eq, ← hg]
      exact orderOf_dvd_iff_pow_eq_one.mpr (hexp g)
    have e := (zmodMulEquivOfIsCyclic p hcard_eq).symm
    let eprod : G ≃* Multiplicative (ZMod p) × Multiplicative (ZMod 1) :=
      { toFun := fun x ↦ (e x, 1)
        invFun := fun y ↦ e.symm y.1
        left_inv := fun x ↦ by simp
        right_inv := fun y ↦ by
          ext
          · simp
          · exact Subsingleton.elim _ _
        map_mul' := fun x y ↦ by simp }
    exact ⟨p, 1, hp.one_lt.le, le_rfl, hpN, one_dvd N, hcard_eq ▸ dvd_rfl, one_dvd _, ⟨eprod⟩⟩
  · have hk2 : k = 2 := by omega
    subst hk2
    obtain ⟨_, hcases⟩ :=
      PaperLib.Group.isMulCommutative_and_exists_mulEquiv_of_card_eq_prime_sq hp hcard_eq
    rcases hcases with he | he
    · let g : Multiplicative (ZMod (p ^ 2)) := Multiplicative.ofAdd (1 : ZMod (p ^ 2))
      have hp2 : 1 < p ^ 2 := one_lt_pow₀ hp.one_lt (by decide)
      have : NeZero (p ^ 2) := ⟨(pow_pos hp.pos 2).ne'⟩
      have hord : orderOf g = p ^ 2 := by
        rw [orderOf_eq_iff (pow_pos hp.pos 2)]
        refine ⟨?_, fun m hmlt hm0 hmpow ↦ ?_⟩
        · change Multiplicative.ofAdd ((p ^ 2 : ℕ) • (1 : ZMod (p ^ 2))) = 1
          simp
        · have hm : ((m : ℕ) : ZMod (p ^ 2)) = 0 := by
            simpa [g] using congrArg Multiplicative.toAdd hmpow
          have hdvd : p ^ 2 ∣ m := (ZMod.natCast_eq_zero_iff m (p ^ 2)).mp hm
          exact absurd (Nat.le_of_dvd hm0 hdvd) (not_le_of_gt hmlt)
      have hp2_N : p ^ 2 ∣ N := by
        rcases he with ⟨e⟩
        rw [← hord]
        exact orderOf_dvd_iff_pow_eq_one.mpr (by
          have h := congrArg e (hexp (e.symm g))
          simpa using h)
      refine ⟨p ^ 2, 1, hp2.le, le_rfl, hp2_N, one_dvd N, hcard_eq ▸ dvd_rfl, one_dvd _, ?_⟩
      rcases he with ⟨e⟩
      exact ⟨{ toFun := fun x ↦ (e x, 1)
               invFun := fun y ↦ e.symm y.1
               left_inv := fun x ↦ by simp
               right_inv := fun y ↦ by
                 ext
                 · simp
                 · exact Subsingleton.elim _ _
               map_mul' := fun x y ↦ by simp }⟩
    · let g : Multiplicative (ZMod p) × Multiplicative (ZMod p) :=
        (Multiplicative.ofAdd (1 : ZMod p), 1)
      have : NeZero p := ⟨hp.ne_zero⟩
      have hord : orderOf g = p := by
        rw [orderOf_eq_iff hp.pos]
        refine ⟨?_, fun m hmlt hm0 hmpow ↦ ?_⟩
        · ext
          · change Multiplicative.ofAdd ((p : ℕ) • (1 : ZMod p)) = 1
            simp
          · simp
        · have hm : ((m : ℕ) : ZMod p) = 0 := by
            simpa [g] using congrArg (fun x ↦ Multiplicative.toAdd x.1) hmpow
          have hdvd : p ∣ m := (ZMod.natCast_eq_zero_iff m p).mp hm
          exact absurd (Nat.le_of_dvd hm0 hdvd) (not_le_of_gt hmlt)
      have hp_N : p ∣ N := by
        rcases he with ⟨e⟩
        rw [← hord]
        exact orderOf_dvd_iff_pow_eq_one.mpr (by
          have h := congrArg e (hexp (e.symm g))
          simpa using h)
      have hp_card : p ∣ Nat.card G := hcard_eq ▸ dvd_pow_self p (by decide)
      exact ⟨p, p, hp.one_lt.le, hp.one_lt.le, hp_N, hp_N, hp_card, hp_card, he⟩

/-- Any finite abelian group of cube-free order and exponent dividing $N \ge 1$ is isomorphic to
$\mathbb{Z}_l \times \mathbb{Z}_s$ with $l \mid N$ and $s \mid N$. -/
theorem exists_mulEquiv_zmod_prod_of_cubefree {A : Type*} [Group A] [IsMulCommutative A] [Finite A]
    (hcube : Nat.Cubefree (Nat.card A)) {N : ℕ} (hN : 1 ≤ N) (hexp : ∀ x : A, x ^ N = 1) :
    ∃ l s : ℕ, 1 ≤ l ∧ 1 ≤ s ∧ l ∣ N ∧ s ∣ N ∧ l ∣ Nat.card A ∧ s ∣ Nat.card A ∧
      Nonempty (A ≃* Multiplicative (ZMod l) × Multiplicative (ZMod s)) := by
  suffices h : ∀ (n : ℕ) (B : Type _) [Group B] [IsMulCommutative B] [Finite B],
      Nat.card B = n → Nat.Cubefree n → (∀ x : B, x ^ N = 1) →
      ∃ l s : ℕ, 1 ≤ l ∧ 1 ≤ s ∧ l ∣ N ∧ s ∣ N ∧ l ∣ n ∧ s ∣ n ∧
        Nonempty (B ≃* Multiplicative (ZMod l) × Multiplicative (ZMod s)) by
    exact h (Nat.card A) A rfl hcube hexp
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro B _ _ _ hcard hcf hexpB
    by_cases hn1 : n = 1
    · subst hn1
      have : Subsingleton B := (Nat.card_eq_one_iff_unique.mp hcard).1
      refine ⟨1, 1, le_rfl, le_rfl, one_dvd N, one_dvd N, one_dvd 1, one_dvd 1, ⟨?_⟩⟩
      exact { toFun := fun _ ↦ (1, 1)
              invFun := fun _ ↦ 1
              left_inv := fun _ ↦ Subsingleton.elim _ _
              right_inv := fun _ ↦ Subsingleton.elim _ _
              map_mul' := fun _ _ ↦ rfl }
    · have hn_pos : 0 < n := hcard ▸ Nat.card_pos
      have hn_gt : 1 < n := by omega
      let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn_gt.ne'
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      have : Fact p.Prime := ⟨hp⟩
      have : Group.IsNilpotent B := by
        let _ : CommGroup B := { ‹Group B› with mul_comm := mul_comm' }
        infer_instance
      let π : Set ℕ := {p}
      let P := Subgroup.piCore π B
      let Q := Subgroup.piCore πᶜ B
      have hP_hall : P.IsHallPiSubgroup π := Subgroup.isHallPiSubgroup_piCore_of_isNilpotent π B
      have hQ_hall : Q.IsHallPiSubgroup πᶜ := Subgroup.isHallPiSubgroup_piCore_of_isNilpotent πᶜ B
      have hP_pgroup : IsPGroup p P := isPiGroup_singleton_iff_isPGroup.mp hP_hall.1
      have hP_dvd_n : Nat.card P ∣ n := hcard ▸ Subgroup.card_subgroup_dvd_card P
      have hP_card_pow : Nat.card P ∣ p ^ 2 := by
        obtain ⟨k, hPk⟩ := hP_pgroup.exists_card_eq
        rw [hPk]
        by_contra hnot
        have hk3 : 3 ≤ k := by
          by_contra hk
          have hk2 : k ≤ 2 := by omega
          exact hnot (pow_dvd_pow p hk2)
        have hp3_dvd : p ^ 3 ∣ n := (pow_dvd_pow p hk3).trans (hPk ▸ hP_dvd_n)
        exact Nat.cubefree_iff.mp hcf p hp hp3_dvd
      have hexpP : ∀ x : P, x ^ N = 1 := fun x ↦ Subtype.ext (hexpB x.1)
      obtain ⟨l₀, s₀, hl₀1, hs₀1, hl₀N, hs₀N, hl₀P, hs₀P, ⟨eP⟩⟩ :=
        prime_pow_cubefree_structure hp hP_pgroup hP_card_pow hN hexpP
      have hPQ_card : Nat.card P * Nat.card Q = n := by
        rw [← hcard, ← Nat.card_prod]
        exact Nat.card_congr (Subgroup.piCoreProdComplMulEquiv π B).toEquiv
      have hQ_idx : Nat.card Q = P.index :=
        Nat.eq_of_mul_eq_mul_left Nat.card_pos (hPQ_card.trans (hcard ▸ P.card_mul_index.symm))
      have hp_not_Q : ¬ p ∣ Nat.card Q := hQ_idx ▸ hP_hall.not_dvd_index hp (by simp [π])
      have hP_gt_one : 1 < Nat.card P := by
        by_contra hle
        have hP1 : Nat.card P = 1 := by
          have := Nat.card_pos (α := P)
          omega
        rw [hP1, one_mul] at hPQ_card
        exact hp_not_Q (hPQ_card ▸ hp_dvd)
      have hQ_lt : Nat.card Q < n := by
        rw [← hPQ_card]
        exact lt_mul_of_one_lt_left Nat.card_pos hP_gt_one
      have hQ_cf : Nat.Cubefree (Nat.card Q) := by
        rw [Nat.cubefree_iff]
        intro r hr hr3
        exact Nat.cubefree_iff.mp hcf r hr
          (hr3.trans ⟨Nat.card P, by rw [← hPQ_card, mul_comm]⟩)
      have hexpQ : ∀ x : Q, x ^ N = 1 := fun x ↦ Subtype.ext (hexpB x.1)
      obtain ⟨l₁, s₁, hl₁1, hs₁1, hl₁N, hs₁N, hl₁Q, hs₁Q, ⟨eQ⟩⟩ :=
        ih (Nat.card Q) hQ_lt Q rfl hQ_cf hexpQ
      have hcop_P_Q : (Nat.card P).Coprime (Nat.card Q) := by
        obtain ⟨k, hPk⟩ := hP_pgroup.exists_card_eq
        rw [hPk]
        exact (hp.coprime_iff_not_dvd.mpr hp_not_Q).pow_left k
      have hcop_l : l₀.Coprime l₁ :=
        (hcop_P_Q.coprime_dvd_left hl₀P).coprime_dvd_right hl₁Q
      have hcop_s : s₀.Coprime s₁ :=
        (hcop_P_Q.coprime_dvd_left hs₀P).coprime_dvd_right hs₁Q
      let swapProd :
          (Multiplicative (ZMod l₀) × Multiplicative (ZMod s₀)) ×
            (Multiplicative (ZMod l₁) × Multiplicative (ZMod s₁)) ≃*
          (Multiplicative (ZMod l₀) × Multiplicative (ZMod l₁)) ×
            (Multiplicative (ZMod s₀) × Multiplicative (ZMod s₁)) :=
        { toFun := fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ ↦ ((a, c), (b, d))
          invFun := fun ⟨⟨a, c⟩, ⟨b, d⟩⟩ ↦ ((a, b), (c, d))
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_mul' := fun _ _ ↦ rfl }
      let eB : B ≃* Multiplicative (ZMod (l₀ * l₁)) × Multiplicative (ZMod (s₀ * s₁)) :=
        (Subgroup.piCoreProdComplMulEquiv π B).symm.trans
          ((eP.prodCongr eQ).trans
            (swapProd.trans
              ((zmodMulEquivProd hcop_l).symm.prodCongr (zmodMulEquivProd hcop_s).symm)))
      refine ⟨l₀ * l₁, s₀ * s₁, Nat.mul_pos hl₀1 hl₁1, Nat.mul_pos hs₀1 hs₁1,
        hcop_l.mul_dvd_of_dvd_of_dvd hl₀N hl₁N, hcop_s.mul_dvd_of_dvd_of_dvd hs₀N hs₁N,
        ?_, ?_, ⟨eB⟩⟩
      · rw [← hPQ_card]
        exact mul_dvd_mul hl₀P hl₁Q
      · rw [← hPQ_card]
        exact mul_dvd_mul hs₀P hs₁Q

/-- Every subgroup $H \le D(2, q)$ of cube-free order over a finite field $F$ is isomorphic to
$\mathbb{Z}_l \times \mathbb{Z}_s$ with $l \mid q - 1$ and $s \mid q - 1$. -/
theorem exists_mulEquiv_zmod_prod_of_le_diagonalTorus {F : Type*} [Field F] [Finite F]
    {H : Subgroup (GL (Fin 2) F)} (hHD : H ≤ TauCeti.diagonalTorus F 2)
    (hcube : Nat.Cubefree (Nat.card H)) :
    ∃ l s : ℕ, 1 ≤ l ∧ 1 ≤ s ∧ l ∣ Nat.card F - 1 ∧ s ∣ Nat.card F - 1 ∧
      Nonempty (H ≃* Multiplicative (ZMod l) × Multiplicative (ZMod s)) := by
  let eD : TauCeti.diagonalTorus F 2 ≃* (Fin 2 → Fˣ) :=
    (TauCeti.diagonalTorusEquiv F 2).symm
  have hcomm_D : IsMulCommutative (TauCeti.diagonalTorus F 2) :=
    ⟨⟨fun a b ↦ eD.injective (by simp [mul_comm (eD a) (eD b)])⟩⟩
  have hcomm_H : IsMulCommutative H :=
    ⟨⟨fun a b ↦ (Subgroup.subgroupOfEquivOfLe hHD).symm.injective
      (mul_comm' ((Subgroup.subgroupOfEquivOfLe hHD).symm a)
        ((Subgroup.subgroupOfEquivOfLe hHD).symm b))⟩⟩
  have hq1_pos : 1 ≤ Nat.card F - 1 := by
    have h1 : 1 < Nat.card F := Finite.one_lt_card
    omega
  have hexp : ∀ x : H, x ^ (Nat.card F - 1) = 1 := by
    intro x
    ext1
    obtain ⟨d₁, d₂, hd⟩ := mem_diagonalTorus_iff_exists_dia.mp (hHD x.2)
    have hord_F : Nat.card Fˣ = Nat.card F - 1 := Nat.card_units F
    have hd1 : d₁ ^ (Nat.card F - 1) = 1 := by
      rw [← hord_F]
      exact orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_natCard d₁)
    have hd2 : d₂ ^ (Nat.card F - 1) = 1 := by
      rw [← hord_F]
      exact orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_natCard d₂)
    change (x : GL (Fin 2) F) ^ (Nat.card F - 1) = 1
    rw [hd, dia_pow, hd1, hd2, dia_one_one]
  obtain ⟨l, s, hl1, hs1, hl, hs, _, _, he⟩ :=
    exists_mulEquiv_zmod_prod_of_cubefree hcube hq1_pos hexp
  exact ⟨l, s, hl1, hs1, hl, hs, he⟩

end ReducibleStructure

/-! ### Cube-free nilpotent commutativity and index-two subgroup helpers -/

section NilpotentAndIndexHelpers

/-- Every finite nilpotent group of cube-free order is commutative. -/
theorem isMulCommutative_of_isNilpotent_of_cubefree {G : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] (hcf : Nat.Cubefree (Nat.card G)) :
    IsMulCommutative G := by
  suffices h : ∀ (n : ℕ) (B : Type _) [Group B] [Finite B] [Group.IsNilpotent B],
      Nat.card B = n → Nat.Cubefree n → IsMulCommutative B by
    exact h (Nat.card G) G rfl hcf
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro B _ _ _ hcard hcfB
    by_cases hn1 : n = 1
    · have : Subsingleton B := (Nat.card_eq_one_iff_unique.mp (hn1 ▸ hcard)).1
      exact ⟨⟨fun a b ↦ Subsingleton.elim _ _⟩⟩
    · have hn_pos : 0 < n := hcard ▸ Nat.card_pos
      have hn_gt : 1 < n := by omega
      let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn_gt.ne'
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      have : Fact p.Prime := ⟨hp⟩
      let π : Set ℕ := {p}
      let P := Subgroup.piCore π B
      let Q := Subgroup.piCore πᶜ B
      have hP_hall : P.IsHallPiSubgroup π := Subgroup.isHallPiSubgroup_piCore_of_isNilpotent π B
      have hQ_hall : Q.IsHallPiSubgroup πᶜ := Subgroup.isHallPiSubgroup_piCore_of_isNilpotent πᶜ B
      have hP_pgroup : IsPGroup p P := isPiGroup_singleton_iff_isPGroup.mp hP_hall.1
      have hP_dvd_n : Nat.card P ∣ n := hcard ▸ Subgroup.card_subgroup_dvd_card P
      have hP_card_pow : Nat.card P ∣ p ^ 2 := by
        obtain ⟨k, hPk⟩ := hP_pgroup.exists_card_eq
        rw [hPk]
        by_contra hnot
        have hk3 : 3 ≤ k := by
          by_contra hk
          have hk2 : k ≤ 2 := by omega
          exact hnot (pow_dvd_pow p hk2)
        have hp3_dvd : p ^ 3 ∣ n := (pow_dvd_pow p hk3).trans (hPk ▸ hP_dvd_n)
        exact Nat.cubefree_iff.mp hcfB p hp hp3_dvd
      have hP_comm : IsMulCommutative P := by
        obtain ⟨k, _, hPk⟩ := (Nat.dvd_prime_pow hp).mp hP_card_pow
        rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk1
        · have hk0' : k = 0 := by omega
          subst hk0'
          rw [pow_zero] at hPk
          have : Subsingleton P := (Nat.card_eq_one_iff_unique.mp hPk).1
          exact ⟨⟨fun a b ↦ Subsingleton.elim _ _⟩⟩
        · rw [pow_one] at hPk
          have : IsCyclic P := isCyclic_of_prime_card hPk
          infer_instance
        · have hk2 : k = 2 := by omega
          subst hk2
          exact IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := p) hPk
      have hPQ_card : Nat.card P * Nat.card Q = n := by
        rw [← hcard, ← Nat.card_prod]
        exact Nat.card_congr (Subgroup.piCoreProdComplMulEquiv π B).toEquiv
      have hQ_idx : Nat.card Q = P.index :=
        Nat.eq_of_mul_eq_mul_left Nat.card_pos (hPQ_card.trans (hcard ▸ P.card_mul_index.symm))
      have hp_not_Q : ¬ p ∣ Nat.card Q := hQ_idx ▸ hP_hall.not_dvd_index hp (by simp [π])
      have hP_gt_one : 1 < Nat.card P := by
        by_contra hle
        have hP1 : Nat.card P = 1 := by
          have := Nat.card_pos (α := P)
          omega
        rw [hP1, one_mul] at hPQ_card
        exact hp_not_Q (hPQ_card ▸ hp_dvd)
      have hQ_lt : Nat.card Q < n := by
        rw [← hPQ_card]
        exact lt_mul_of_one_lt_left Nat.card_pos hP_gt_one
      have hQ_cf : Nat.Cubefree (Nat.card Q) := by
        rw [Nat.cubefree_iff]
        intro r hr hr3
        exact Nat.cubefree_iff.mp hcfB r hr
          (hr3.trans ⟨Nat.card P, by rw [← hPQ_card, mul_comm]⟩)
      have hQ_comm : IsMulCommutative Q := ih (Nat.card Q) hQ_lt Q rfl hQ_cf
      have hprod_comm : IsMulCommutative (↥P × ↥Q) := inferInstance
      exact (Subgroup.piCoreProdComplMulEquiv π B).surjective.isMulCommutative

/-- Intersecting an index-$2$ normal subgroup $N \trianglelefteq M$ with a subgroup $H \le M$
not contained in $N$ yields an index-$2$ normal subgroup $H \cap N \trianglelefteq H$. -/
theorem index_subgroup_of_mem_coset_le_normal {G : Type*} [Group G] [Finite G]
    {M N H : Subgroup G} (hHM : H ≤ M) (_hN : (N.subgroupOf M).Normal)
    (hidx2 : (N.subgroupOf M).index = 2) (hnot : ¬ H ≤ N) :
    ((H ⊓ N).subgroupOf H).Normal ∧ ((H ⊓ N).subgroupOf H).index = 2 := by
  let q : M →* M ⧸ N.subgroupOf M := QuotientGroup.mk' (N.subgroupOf M)
  let qH : H →* M ⧸ N.subgroupOf M := q.comp (Subgroup.inclusion hHM)
  have hker : qH.ker = (H ⊓ N).subgroupOf H := by
    ext ⟨x, hx⟩
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subgroup.mem_inf]
    change q ⟨x, hHM hx⟩ = 1 ↔ x ∈ H ∧ x ∈ N
    simp only [q, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    exact ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩
  have hnorm : ((H ⊓ N).subgroupOf H).Normal := hker ▸ inferInstance
  have hcardQ : Nat.card (M ⧸ N.subgroupOf M) = 2 := by
    rw [← Subgroup.index_eq_card]; exact hidx2
  have hne : qH.range ≠ ⊥ := by
    intro hbot
    apply hnot
    intro x hx
    have hxker : (⟨x, hx⟩ : H) ∈ qH.ker := by
      rw [MonoidHom.mem_ker]
      have hmem : qH ⟨x, hx⟩ ∈ (⊥ : Subgroup (M ⧸ N.subgroupOf M)) := by
        rw [← hbot]
        exact ⟨⟨x, hx⟩, rfl⟩
      simpa using hmem
    rw [hker, Subgroup.mem_subgroupOf, Subgroup.mem_inf] at hxker
    exact hxker.2
  have hdvd : Nat.card qH.range ∣ 2 := hcardQ ▸ Subgroup.card_subgroup_dvd_card qH.range
  have hgt1 : 1 < Nat.card qH.range := by
    have : Nontrivial qH.range := by
      by_contra hnot_nt
      rw [not_nontrivial_iff_subsingleton] at hnot_nt
      apply hne
      rw [eq_bot_iff]
      intro y hy
      exact Subtype.ext_iff.mp (Subsingleton.elim (⟨y, hy⟩ : qH.range) 1)
    exact Finite.one_lt_card
  have hcardR : Nat.card qH.range = 2 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
    · omega
    · exact h2
  have hidx : ((H ⊓ N).subgroupOf H).index = 2 := by
    rw [← hker, Subgroup.index_eq_card]
    have heq := Nat.card_congr (QuotientGroup.quotientKerEquivRange qH).toEquiv
    rw [heq, hcardR]
  exact ⟨hnorm, hidx⟩

end NilpotentAndIndexHelpers

end Papers.arxiv_2409_08571
