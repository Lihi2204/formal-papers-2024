module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. El bourkadi, M. W. Mansouri,
   "Cosymplectic Jacobi-Jordan Algebras", arXiv:2405.15785, https://arxiv.org/abs/2405.15785.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_15785/README.md.
-/

public import Papers.arxiv_2405_15785.Defs
public import PaperLib.Algebra.NonAssociative.JacobiJordan.LowDimSymplectic
public import PaperLib.Algebra.NonAssociative.Ideal
public import TauCeti.LinearAlgebra.Alternating.TopDegree
public import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases

/-!
# Cosymplectic Jacobi–Jordan Algebras: Section 3 and Divided-Power Characterization

Formalization of Example 1 (`e^{12} + 2 e^{23}` disproof), divided-power characterizations
(`ZMod 5` counterexamples), and Section 3 (`Remark 4`, `Lemmas 3.1–3.2`, `Propositions 3.1–3.3`,
`Theorem 3.1`) of S. El bourkadi and M. W. Mansouri, *Cosymplectic Jacobi-Jordan Algebras*
(`arXiv:2405.15785`). All proofs use standard Lean axioms.
-/

public section
namespace Papers.arxiv_2405_15785
open Module
open LinearMap (BilinForm ker)
open AlternatingMap (wedge dividedPow wedgePow)
open JacobiJordan (H4 IsSymplectic IsAntiderivation adjointRep adjointRep_apply
  symplecticProduct SymplecticEquiv)

private theorem nondegenerate_of_isAlt_separatingLeft {K V : Type*} [CommRing K] [AddCommGroup V]
    [Module K V] {B : BilinForm K V} (hB : B.IsAlt) (hsep : ∀ x, (∀ y, B x y = 0) → x = 0) :
    B.Nondegenerate := ⟨hsep, fun x hx ↦ hsep x fun y ↦ by rw [← hB.neg_eq, hx y, neg_zero]⟩
private theorem exists_apply_ne_zero {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    {α : Dual K V} (hα : α ≠ 0) : ∃ z : V, α z ≠ 0 := by
  by_contra! h0; exact hα (LinearMap.ext h0)

/-! ### 1. Example 1 literal disproof (`e^{12} + 2 e^{23}` on `H4`) -/
/-- Literal bilinear form `e^{12} + 2 e^{23}` written in Example 1 on `H4 K`. -/
def h4LiteralForm (K : Type*) [Field K] : BilinForm K (H4 K) := LinearMap.mk₂ K
  (fun u v ↦ (u.toTuple 0 * v.toTuple 1 - u.toTuple 1 * v.toTuple 0) +
    2 * (u.toTuple 1 * v.toTuple 2 - u.toTuple 2 * v.toTuple 1))
  (fun _ _ _ ↦ by simp [H4.toTuple_add]; ring) (fun _ _ _ ↦ by simp [H4.toTuple_smul]; ring)
  (fun _ _ _ ↦ by simp [H4.toTuple_add]; ring) (fun _ _ _ ↦ by simp [H4.toTuple_smul]; ring)
theorem h4LiteralForm_def (K : Type*) [Field K] (u v : H4 K) : h4LiteralForm K u v =
    (u.toTuple 0 * v.toTuple 1 - u.toTuple 1 * v.toTuple 0) +
      2 * (u.toTuple 1 * v.toTuple 2 - u.toTuple 2 * v.toTuple 1) := by rfl
@[simp, grind =] theorem h4LiteralForm_apply {K : Type*} [Field K] (u v : H4 K) :
    h4LiteralForm K u v = (u.toTuple 0 * v.toTuple 1 - u.toTuple 1 * v.toTuple 0) +
      2 * (u.toTuple 1 * v.toTuple 2 - u.toTuple 2 * v.toTuple 1) := by rfl
/-- Over every field `K`, `e^{12} + 2 e^{23}` is degenerate (`e_4` lies in its radical). -/
theorem not_isSymplectic_h4LiteralForm (K : Type*) [Field K] :
    ¬ IsSymplectic (h4LiteralForm K) := fun h ↦ by
  simpa [H4.toTuple_eVec] using
    congrArg (·.toTuple 3) (h.nondegenerate.1 (H4.eVec 3) fun v ↦ by simp [H4.toTuple_eVec])
/-- Over any field `K`, the cyclic cocycle sum on `(e_1, e_1, e_3)` equals `2`. -/
theorem h4LiteralForm_cyclic_witness (K : Type*) [Field K] : h4LiteralForm K (H4.eVec 0 * H4.eVec 0)
    (H4.eVec 2) + h4LiteralForm K (H4.eVec 0 * H4.eVec 2) (H4.eVec 0) +
    h4LiteralForm K (H4.eVec 2 * H4.eVec 0) (H4.eVec 0) = (2 : K) := by
  rw [H4.eVec_zero_mul_zero, H4.eVec_zero_mul_two, H4.eVec_two_mul_zero]; simp [H4.toTuple_eVec]

/-! ### 2. Divided-power characterization and `ZMod 5` counterexamples -/
section DividedPowerEquivalence
open AlternatingMap (domDomCongr curryLeft domDomCongr_apply domDomCongr_zero
  curryLeft_apply_apply curryLeft_wedge curryLeft_dividedPow_succ wedge_compLinearMap
  wedge_zero_left wedge_smul_right dividedPow_compLinearMap wedge_zero_deg_right_apply
  wedge_zero_deg_left_apply wedgePow_two_eq_factorial_smul_dividedPow curryLeftZeroLinearEquiv
  curryLeftZeroLinearEquiv_apply domDomCongr_finCongr_trans mem_radical_fin_succ_iff
  isNondegenerate_topDegree_iff_ne_zero curryLeft_compLinearMap_subtype_eq_zero_iff)
open LinearMap.IsAlt (toAlternatingMap_apply)

private theorem wedge_one_domDomCongr_cons {R M A : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [CommRing A] [Algebra R A] : ∀ {l : ℕ} (φ : M [⋀^Fin 1]→ₗ[R] A)
      (ψ : M [⋀^Fin l]→ₗ[R] A) (e : M) (w : Fin l → M), (∀ i, φ ![w i] = 0) →
      ((wedge φ ψ).domDomCongr (finCongr (Nat.add_comm 1 l))) (Fin.cons e w) = φ ![e] * ψ w
  | 0, φ, ψ, e, w, _ => by
    rw [domDomCongr_apply, show Fin.cons e w ∘ ⇑(finCongr (Nat.add_comm 1 0)) = ![e] from
      funext fun i ↦ by fin_cases i; rfl, wedge_zero_deg_right_apply,
      congrArg ψ (Subsingleton.elim _ w)]
  | l + 1, φ, ψ, e, w, hw => by
    let w₀ := w ∘ ⇑(finCongr (Nat.add_comm 1 l))
    let S := ker (curryLeftZeroLinearEquiv R M A R φ)
    rw [domDomCongr_apply, show Fin.cons e w ∘ ⇑(finCongr (Nat.add_comm 1 (l + 1))) =
      Fin.cons e w₀ from funext fun i ↦ by induction i using Fin.cases <;> rfl]
    change (wedge φ ψ).curryLeft e w₀ = _; rw [curryLeft_wedge]
    simp only [add_apply, domDomCongr_apply, show (-1 : ℤ) ^ (0 + 1) = -1 by decide,
      neg_one_smul, neg_apply, wedge_zero_deg_left_apply]
    have hφker : φ.compLinearMap S.subtype = 0 := AlternatingMap.ext fun u ↦ by
      have hu := LinearMap.mem_ker.mp (u 0).2; rw [curryLeftZeroLinearEquiv_apply] at hu
      change φ (fun i ↦ S.subtype (u i)) = 0
      rwa [show (fun i ↦ S.subtype (u i)) = ![((u 0 : S) : M)] from
        funext fun i ↦ by fin_cases i; rfl]
    have hkill : wedge φ (ψ.curryLeft e) w₀ = 0 := congrArg (· fun i ↦ ⟨w₀ i, by
      rw [LinearMap.mem_ker, curryLeftZeroLinearEquiv_apply]; exact hw _⟩) (by
        rw [wedge_compLinearMap, hφker, wedge_zero_left] :
          (wedge φ (ψ.curryLeft e)).compLinearMap S.subtype = 0)
    rw [show (φ.curryLeft e) 0 = φ ![e] by simp [curryLeft_apply_apply],
      show (w₀ ∘ ⇑(finCongr (show 0 + (l + 1) = 1 + l by omega))) ∘ Fin.natAdd 0 = w by
        ext i; simp [w₀], hkill, neg_zero, add_zero]

private def sympTuple {W : Type*} : ∀ {m : ℕ}, (Fin m ⊕ Fin m → W) → (Fin (2 * m) → W)
  | 0, _ => Fin.elim0
  | _ + 1, b => Fin.cons (b (.inr 0))
    (Fin.cons (b (.inl 0)) (sympTuple (b ∘ .map Fin.succ Fin.succ)))
private theorem sympTuple_mem {W : Type*} :
    ∀ {m : ℕ} (b : Fin m ⊕ Fin m → W) (i : Fin (2 * m)), ∃ j, sympTuple b i = b j
  | 0, _, i => Fin.elim0 i
  | _ + 1, _, i => Fin.cases ⟨.inr 0, rfl⟩ (Fin.cases ⟨.inl 0, rfl⟩ fun k ↦
    let ⟨j, hj⟩ := sympTuple_mem _ k; ⟨Sum.map Fin.succ Fin.succ j, hj⟩) i
private theorem dividedPow_sympTuple_eq_one {K W : Type*} [Field K] [AddCommGroup W] [Module K W] :
    ∀ {m : ℕ} (Ω : W [⋀^Fin 2]→ₗ[K] K) (b : Fin m ⊕ Fin m → W),
      (∀ x y, Ω ![b x, b y] = Matrix.J (Fin m) K x y) → dividedPow Ω m (sympTuple b) = 1
  | 0, _, _, _ => by simp [sympTuple]
  | m + 1, Ω, b, hb => by
    let b' := b ∘ Sum.map Fin.succ Fin.succ
    have hb' : ∀ x y, Ω ![b' x, b' y] = Matrix.J (Fin m) K x y := fun x y ↦ by
      change Ω ![b (Sum.map Fin.succ Fin.succ x), b (Sum.map Fin.succ Fin.succ y)] = _
      rw [hb]; rcases x with x | x <;> rcases y with y | y <;>
        simp [Matrix.J, Matrix.one_apply, Fin.succ_inj]
    have hkill (i : Fin (2 * m)) : (Ω.curryLeft (b (Sum.inr 0))) ![sympTuple b' i] = 0 := by
      obtain ⟨j, hj⟩ := sympTuple_mem b' i
      rw [curryLeft_apply_apply, hj]; dsimp only [b', Function.comp_apply]; rw [hb]
      rcases j with j | j <;> simp [Matrix.J, (Fin.succ_ne_zero j).symm]
    have hfe : (Ω.curryLeft (b (Sum.inr 0))) ![b (Sum.inl 0)] = 1 := by
      simpa [curryLeft_apply_apply, Matrix.J] using hb (Sum.inr 0) (Sum.inl 0)
    change ((dividedPow Ω (m + 1)).curryLeft (b (Sum.inr 0)))
      (Fin.cons (b (Sum.inl 0)) (sympTuple b')) = 1
    rw [curryLeft_dividedPow_succ, wedge_one_domDomCongr_cons _ _ _ _ hkill, hfe,
      dividedPow_sympTuple_eq_one Ω b' hb', mul_one]

/-- **Characteristic-free Pfaffian nondegeneracy criterion**: on a `2n`-dim space, `ω` is
nondegenerate iff `γ_n(ω) ≠ 0`. -/
theorem isNondegenerate_iff_dividedPow_ne_zero {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {ω : BilinForm K V} (hω : ω.IsAlt) {n : ℕ}
    (hdim : finrank K V = 2 * n) : ω.Nondegenerate ↔ dividedPow hω.toAlternatingMap n ≠ 0 := by
  refine ⟨fun hnd ↦ ?_, fun hne ↦ nondegenerate_of_isAlt_separatingLeft hω fun x hx ↦ ?_⟩
  · obtain ⟨m, b, hb⟩ := hω.exists_basis_toMatrix_eq_J hnd
    have hm : m = n := by have hc := finrank_eq_card_basis b; simp [hdim] at hc; omega
    subst hm; intro h0
    have hev := dividedPow_sympTuple_eq_one hω.toAlternatingMap b fun x y ↦ by
      rw [toAlternatingMap_apply hω ![b x, b y]]; change ω (b x) (b y) = _
      rw [← LinearMap.BilinForm.toMatrix_apply, hb]
    rw [h0, zero_apply] at hev; exact zero_ne_one hev
  · by_contra hx0; have : Nontrivial V := ⟨⟨x, 0, hx0⟩⟩
    have hpos : 0 < n := by have := Module.finrank_pos (R := K) (M := V); omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hcur : hω.toAlternatingMap.curryLeft x = 0 := AlternatingMap.ext fun v ↦ by
      rw [curryLeft_apply_apply, toAlternatingMap_apply hω (Matrix.vecCons x v),
        Matrix.cons_val_zero, Matrix.cons_val_one, zero_apply]; exact hx _
    have hrad : x ∈ (dividedPow hω.toAlternatingMap (m + 1)).radical := by
      rw [mem_radical_fin_succ_iff, curryLeft_dividedPow_succ, hcur, wedge_zero_left,
        domDomCongr_zero]
    exact hx0 <| ((isNondegenerate_topDegree_iff_ne_zero (by omega)
      (dividedPow hω.toAlternatingMap (m + 1))).2 hne).eq_zero_of_mem_radical hrad

/-- **Remark 3 under `(n! : K) ≠ 0`**: on a `2n`-dim space, `ω` is nondegenerate iff `ω^n ≠ 0`. -/
theorem isNondegenerate_iff_wedgePow_ne_zero_of_factorial_ne_zero {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {ω : BilinForm K V} (hω : ω.IsAlt)
    {n : ℕ} (hdim : finrank K V = 2 * n) (hfac : (n.factorial : K) ≠ 0) :
    ω.Nondegenerate ↔ wedgePow hω.toAlternatingMap n ≠ 0 := by
  rw [isNondegenerate_iff_dividedPow_ne_zero hω hdim, wedgePow_two_eq_factorial_smul_dividedPow,
    ← Nat.cast_smul_eq_nsmul K]
  exact ⟨smul_ne_zero hfac, right_ne_zero_of_smul⟩

section AlmostCosymplectic
variable {K J : Type*} [Field K] [AddCommGroup J] [Module K J]
private theorem finrank_ker_add_one [FiniteDimensional K J] {α : Dual K J} (hα : α ≠ 0) :
    finrank K (ker α) + 1 = finrank K J := by
  obtain ⟨z, hz⟩ := exists_apply_ne_zero hα
  have hr : LinearMap.range α = ⊤ := Submodule.eq_top_iff'.mpr fun c ↦
    ⟨(c * (α z)⁻¹) • z, by simp [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hz]⟩
  have hkr := LinearMap.finrank_range_add_finrank_ker α
  rwa [hr, finrank_top, Module.finrank_self, add_comm] at hkr
private theorem odd_finrank_of_ne_zero_of_restrict [FiniteDimensional K J] {α : Dual K J}
    {ω : BilinForm K J} (hω : ω.IsAlt) (hα : α ≠ 0) (hnd : (ω.restrict (ker α)).Nondegenerate) :
    ∃ n : ℕ, finrank K (ker α) = 2 * n ∧ finrank K J = 2 * n + 1 := by
  have hkr := finrank_ker_add_one hα
  obtain ⟨n, _⟩ := LinearMap.BilinForm.IsAlt.even_finrank (fun x ↦ hω x.1) hnd
  exact ⟨n, by omega, by omega⟩
private theorem wedge_toOneForm_dividedPow_cons {α : Dual K J} {ω : BilinForm K J} (hω : ω.IsAlt)
    (n : ℕ) (z : J) (v : Fin (2 * n) → ker α) : ((wedge (toOneForm α)
      (dividedPow hω.toAlternatingMap n)).domDomCongr (finCongr (Nat.add_comm 1 (2 * n))))
      (Fin.cons z ((ker α).subtype ∘ v)) = α z * dividedPow (show (ω.restrict (ker α)).IsAlt
        from fun x ↦ hω x.1).toAlternatingMap n v := by
  let hωK : (ω.restrict (ker α)).IsAlt := fun x ↦ hω x.1
  have hres : hωK.toAlternatingMap = hω.toAlternatingMap.compLinearMap (ker α).subtype :=
    AlternatingMap.ext fun u ↦ by
      rw [AlternatingMap.compLinearMap_apply, toAlternatingMap_apply hωK u,
        toAlternatingMap_apply hω (fun i ↦ (ker α).subtype (u i))]; rfl
  rw [wedge_one_domDomCongr_cons _ _ _ _ (fun i ↦ by simp [LinearMap.mem_ker.mp (v i).2]),
    toOneForm_apply, Matrix.cons_val_zero]
  congr 1; change (dividedPow hω.toAlternatingMap n).compLinearMap (ker α).subtype v = _
  rw [dividedPow_compLinearMap, hres]

/-- **Characteristic-free divided-power equivalence**: `(α, ω)` is almost cosymplectic iff
`dim J = 2n + 1` and `α ∧ γ_n(ω) ≠ 0`. -/
theorem isAlmostCosymplectic_iff_dividedPow [FiniteDimensional K J] (α : Dual K J)
    (ω : BilinForm K J) : IsAlmostCosymplectic α ω ↔ IsAlmostCosymplecticDivided α ω := by
  rw [isAlmostCosymplecticDivided_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨hω, hα, hnd⟩; obtain ⟨n, hker, hdim⟩ := odd_finrank_of_ne_zero_of_restrict hω hα hnd
    have hωK : (ω.restrict (ker α)).IsAlt := fun x ↦ hω x.1
    obtain ⟨v, hv⟩ : ∃ v, dividedPow hωK.toAlternatingMap n v ≠ 0 := by
      by_contra! h0
      exact (isNondegenerate_iff_dividedPow_ne_zero hωK hker).1 hnd (AlternatingMap.ext h0)
    obtain ⟨z, hz⟩ := exists_apply_ne_zero hα
    refine ⟨hω, n, hdim, fun hzero ↦ mul_ne_zero hz hv ?_⟩
    have hev := wedge_toOneForm_dividedPow_cons hω n z v
    rwa [hzero, domDomCongr_zero, zero_apply, eq_comm] at hev
  · rintro ⟨hω, n, hdim, hne⟩
    have hα : α ≠ 0 := fun h0 ↦ hne <| by
      rw [show toOneForm α = 0 from by ext v; simp [h0], wedge_zero_left]
    obtain ⟨z₀, hz₀⟩ := exists_apply_ne_zero hα; let z := (α z₀)⁻¹ • z₀
    have hz : α z = 1 := by simp [z, inv_mul_cancel₀ hz₀]
    have hker : finrank K (ker α) = 2 * n := by have := finrank_ker_add_one hα; omega
    refine ⟨hω, hα, (isNondegenerate_iff_dividedPow_ne_zero (fun x ↦ hω x.1) hker).2 fun h0 ↦ ?_⟩
    let Ω := (wedge (toOneForm α) (dividedPow hω.toAlternatingMap n)).domDomCongr
      (finCongr (Nat.add_comm 1 (2 * n)))
    have hΩ0 : Ω = 0 := (curryLeft_compLinearMap_subtype_eq_zero_iff hdim Ω hz).1 <| by
      ext v
      change Ω (Fin.cons z ((ker α).subtype ∘ v)) = 0
      rw [show Ω = (wedge (toOneForm α) (dividedPow hω.toAlternatingMap n)).domDomCongr
        (finCongr (Nat.add_comm 1 (2 * n))) from rfl,
        wedge_toOneForm_dividedPow_cons hω n z v, h0, zero_apply, mul_zero]
    apply hne; simpa [Ω, domDomCongr_finCongr_trans] using
      congrArg (domDomCongr (finCongr (Nat.add_comm (2 * n) 1))) hΩ0

/-- **Paper equivalence under `(n! : K) ≠ 0`**: `IsAlmostCosymplectic` iff `α ∧ ω^n ≠ 0`. -/
theorem isAlmostCosymplectic_iff_literal_of_factorial_ne_zero [FiniteDimensional K J] (α : Dual K J)
    (ω : BilinForm K J) (hfac : ((finrank K J / 2).factorial : K) ≠ 0) :
    IsAlmostCosymplectic α ω ↔ IsAlmostCosymplecticLiteral α ω := by
  rw [isAlmostCosymplectic_iff_dividedPow, isAlmostCosymplecticDivided_iff,
    isAlmostCosymplecticLiteral_iff]
  constructor <;> rintro ⟨hω, n, hdim, hne⟩ <;> refine ⟨hω, n, hdim, ?_⟩ <;>
    rw [show finrank K J / 2 = n by omega] at hfac <;>
    rw [wedgePow_two_eq_factorial_smul_dividedPow, ← Nat.cast_smul_eq_nsmul K,
      wedge_smul_right] at *
  · exact smul_ne_zero hfac hne
  · exact right_ne_zero_of_smul hne
/-- Fixed-dimension corollary of `isAlmostCosymplectic_iff_literal_of_factorial_ne_zero`. -/
theorem isAlmostCosymplectic_iff_literal_of_finrank_eq [FiniteDimensional K J] {α : Dual K J}
    {ω : BilinForm K J} {n : ℕ} (hdim : finrank K J = 2 * n + 1) (hfac : (n.factorial : K) ≠ 0) :
    IsAlmostCosymplectic α ω ↔ IsAlmostCosymplecticLiteral α ω :=
  isAlmostCosymplectic_iff_literal_of_factorial_ne_zero α ω
    (by rwa [show finrank K J / 2 = n by omega])
end AlmostCosymplectic
end DividedPowerEquivalence

/-- Abelian (zero-multiplication) Jacobi–Jordan algebra wrapper on a module `V`. -/
@[expose] def AbelianJJ (V : Type*) : Type _ := V
namespace AbelianJJ
variable {V : Type*}
local notation "AJ" => AbelianJJ V
/-- Canonical equivalence `V ≃ AbelianJJ V`. -/ def of : V ≃ AJ := Equiv.refl V
/-- Underlying vector of `x : AbelianJJ V`. -/ def val (x : AJ) : V := (of (V := V)).symm x
@[simp, grind =] theorem val_of (v : V) : (of v).val = v := by rfl
@[simp, grind =] theorem of_val (x : AJ) : of x.val = x := by rfl
@[ext] theorem ext {x y : AJ} (h : x.val = y.val) : x = y := (of (V := V)).symm.injective h
instance instMul [Zero V] : Mul AJ where mul _ _ := of 0
variable [AddCommGroup V]
instance instAddCommGroup : AddCommGroup AJ := inferInstanceAs (AddCommGroup V)
@[simp, grind =] theorem val_add (x y : AJ) : (x + y).val = x.val + y.val := by rfl
@[simp, grind =] theorem mul_eq_zero (x y : AJ) : x * y = 0 := by rfl
instance instNonUnitalNonAssocCommRing : NonUnitalNonAssocCommRing AJ :=
  { left_distrib := fun _ _ _ ↦ by simp, right_distrib := fun _ _ _ ↦ by simp,
    zero_mul := fun _ ↦ by simp, mul_zero := fun _ ↦ by simp, mul_comm := fun _ _ ↦ by simp }
instance instIsJacobiJordan : IsJacobiJordan AJ := ⟨fun _ _ _ ↦ by simp⟩
section
variable {R : Type*} [Semiring R] [Module R V]
instance instModule : Module R AJ := inferInstanceAs (Module R V)
@[simp, grind =] theorem val_smul (r : R) (x : AJ) : (r • x).val = r • x.val := by rfl
instance instIsScalarTower : IsScalarTower R AJ AJ := ⟨fun _ _ _ ↦ by simp⟩
instance instSMulCommClass : SMulCommClass R AJ AJ := ⟨fun _ _ _ ↦ by simp⟩
instance instFinite [Module.Finite R V] : Module.Finite R AJ := inferInstanceAs (Module.Finite R V)
end
theorem finrank_eq (K : Type*) [DivisionRing K] [Module K V] : finrank K AJ = finrank K V :=
  (LinearEquiv.refl K V).finrank_eq
end AbelianJJ

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

private noncomputable def stdSympShift (K : Type*) [Field K] (n s : ℕ) :
    BilinForm K (AbelianJJ (Fin (2 * n + s) → K)) := LinearMap.mk₂ K
  (fun x y ↦ ∑ i : Fin n, (x.val ⟨2 * i.1 + s, by omega⟩ * y.val ⟨2 * i.1 + s + 1, by omega⟩ -
    x.val ⟨2 * i.1 + s + 1, by omega⟩ * y.val ⟨2 * i.1 + s, by omega⟩))
  (fun _ _ _ ↦ by simp [Finset.sum_add_distrib, add_mul, sub_eq_add_neg]; abel)
  (fun _ _ _ ↦ by simp [Finset.mul_sum, mul_sub, mul_assoc])
  (fun _ _ _ ↦ by simp [Finset.sum_add_distrib, mul_add, sub_eq_add_neg]; abel)
  (fun _ _ _ ↦ by simp [Finset.mul_sum, mul_sub, mul_left_comm])
private theorem stdSympShift_isAlt {K : Type*} [Field K] (n s : ℕ) :
    (stdSympShift K n s).IsAlt := fun _ ↦ by
  change ∑ _ : Fin n, _ = 0; exact Finset.sum_eq_zero fun _ _ ↦ by ring
private theorem stdSympShift_eq_zero_of_ge {K : Type*} [Field K] {n s : ℕ}
    (x : AbelianJJ (Fin (2 * n + s) → K)) (h : ∀ j : Fin n,
      stdSympShift K n s x (AbelianJJ.of (Pi.single ⟨2 * j.1 + s + 1, by omega⟩ 1)) = 0 ∧
      stdSympShift K n s x (AbelianJJ.of (Pi.single ⟨2 * j.1 + s, by omega⟩ 1)) = 0)
    {k : Fin (2 * n + s)} (hk : s ≤ k.1) : x.val k = 0 := by
  let j : Fin n := ⟨(k.1 - s) / 2, by omega⟩; obtain ⟨h1, h2⟩ := h j
  have fne (a b : ℕ) (ha : a < 2 * n + s) (hb : b < 2 * n + s) (hab : a ≠ b) :
      (Pi.single (⟨b, hb⟩ : Fin (2 * n + s)) (1 : K) : Fin _ → K) ⟨a, ha⟩ = 0 :=
    Pi.single_eq_of_ne (M := fun _ : Fin _ ↦ K) (Fin.ne_of_val_ne hab) 1
  change ∑ i : Fin n, (x.val _ * _ - x.val _ * _) = 0 at h1 h2
  simp only [AbelianJJ.val_of] at h1 h2
  rw [Finset.sum_eq_single j (fun i _ hij ↦ by
    have : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
    rw [fne _ _ _ _ (by omega), fne _ _ _ _ (by omega)]; ring) (by simp)] at h1 h2
  rw [Pi.single_eq_same, fne _ _ _ _ (by omega), mul_one, mul_zero, sub_zero] at h1
  rw [fne _ _ _ _ (by omega), Pi.single_eq_same, mul_zero, mul_one, zero_sub, neg_eq_zero] at h2
  rcases Nat.mod_two_eq_zero_or_one (k.1 - s) with hm | hm
  · rwa [show k = ⟨2 * j.1 + s, by omega⟩ from Fin.ext (by dsimp [j]; omega)]
  · rwa [show k = ⟨2 * j.1 + s + 1, by omega⟩ from Fin.ext (by dsimp [j]; omega)]
private theorem wedgePow_five_eq_zero_zmod5 {V : Type*} [AddCommGroup V] [Module (ZMod 5) V]
    (Ω : V [⋀^Fin 2]→ₗ[ZMod 5] ZMod 5) : wedgePow Ω 5 = 0 := by
  rw [AlternatingMap.wedgePow_two_eq_factorial_smul_dividedPow, ← Nat.cast_smul_eq_nsmul (ZMod 5),
    show ((5 : ℕ).factorial : ZMod 5) = 0 by decide, zero_smul]

/-- Over `ZMod 5`, there is a `10`-dim symplectic JJ-algebra with `ω^5 = 0` and `γ_5(ω) ≠ 0`. -/
theorem exists_symplectic_wedgePow_eq_zero_zmod5 : ∃ (ω : BilinForm (ZMod 5)
    (AbelianJJ (Fin 10 → ZMod 5))) (hω : ω.IsAlt), IsSymplectic ω ∧
      dividedPow hω.toAlternatingMap 5 ≠ 0 ∧ wedgePow hω.toAlternatingMap 5 = 0 := by
  let ω := stdSympShift (ZMod 5) 5 0; have hω := stdSympShift_isAlt (K := ZMod 5) 5 0
  have hnd : ω.Nondegenerate := nondegenerate_of_isAlt_separatingLeft hω fun x hx ↦
    AbelianJJ.ext <| funext fun _ ↦ stdSympShift_eq_zero_of_ge x (fun _ ↦ ⟨hx _, hx _⟩) (by omega)
  have hdim : finrank (ZMod 5) (AbelianJJ (Fin 10 → ZMod 5)) = 2 * 5 := by
    rw [AbelianJJ.finrank_eq (ZMod 5), Module.finrank_fin_fun]
  exact ⟨ω, hω, ⟨hω, hnd, fun _ _ _ ↦ by simp⟩,
    (isNondegenerate_iff_dividedPow_ne_zero hω hdim).1 hnd, wedgePow_five_eq_zero_zmod5 _⟩

/-- Over `ZMod 5`, there is an `11`-dim cosymplectic JJ-algebra satisfying
`IsAlmostCosymplecticDivided α ω` while failing `IsAlmostCosymplecticLiteral α ω`. -/
theorem exists_cosymplectic_not_almostCosymplecticLiteral_zmod5 : ∃ (α : Dual (ZMod 5)
    (AbelianJJ (Fin 11 → ZMod 5))) (ω : BilinForm (ZMod 5) (AbelianJJ (Fin 11 → ZMod 5))),
      IsCosymplectic α ω ∧ IsAlmostCosymplecticDivided α ω ∧ ¬ IsAlmostCosymplecticLiteral α ω := by
  let α : Dual (ZMod 5) (AbelianJJ (Fin 11 → ZMod 5)) :=
    { toFun := fun x ↦ x.val 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let ω := stdSympShift (ZMod 5) 5 1; have hω := stdSympShift_isAlt (K := ZMod 5) 5 1
  have hα : α ≠ 0 := fun h0 ↦ by
    have h1 := LinearMap.congr_fun h0 (AbelianJJ.of (Pi.single (0 : Fin 11) (1 : ZMod 5)))
    change (Pi.single (M := fun _ : Fin 11 ↦ ZMod 5) 0 (1 : ZMod 5)) 0 = 0 at h1; simp at h1
  have hnd : (ω.restrict (ker α)).Nondegenerate := nondegenerate_of_isAlt_separatingLeft
    (fun x ↦ hω x.1) fun x hx ↦ Subtype.ext <| AbelianJJ.ext <| funext fun k ↦ by
      rcases Nat.eq_zero_or_pos k.1 with hk | hk
      · rw [show k = 0 from Fin.ext hk]; exact LinearMap.mem_ker.mp x.2
      · exact stdSympShift_eq_zero_of_ge x.1 (fun j ↦
          ⟨hx ⟨AbelianJJ.of (Pi.single (⟨2 * j.1 + 1 + 1, by omega⟩ : Fin 11) (1 : ZMod 5)),
            LinearMap.mem_ker.mpr <| by
              change (Pi.single (⟨2 * j.1 + 1 + 1, by omega⟩ : Fin 11)
                (1 : ZMod 5) : Fin 11 → ZMod 5) 0 = 0
              exact Pi.single_eq_of_ne (Fin.ne_of_val_ne (Nat.zero_ne_add_one _)) 1⟩,
           hx ⟨AbelianJJ.of (Pi.single (⟨2 * j.1 + 1, by omega⟩ : Fin 11) (1 : ZMod 5)),
            LinearMap.mem_ker.mpr <| by
              change (Pi.single (⟨2 * j.1 + 1, by omega⟩ : Fin 11)
                (1 : ZMod 5) : Fin 11 → ZMod 5) 0 = 0
              exact Pi.single_eq_of_ne (Fin.ne_of_val_ne (Nat.zero_ne_add_one _)) 1⟩⟩) hk
  have hcos : IsCosymplectic α ω := ⟨⟨hω, hα, hnd⟩, by simp, by simp⟩
  refine ⟨α, ω, hcos, (isAlmostCosymplectic_iff_dividedPow α ω).1 hcos.toIsAlmostCosymplectic, ?_⟩
  rw [isAlmostCosymplecticLiteral_iff]; rintro ⟨_, n, hdim, hne⟩
  have hn5 : n = 5 := by
    have := AbelianJJ.finrank_eq (ZMod 5) (V := Fin 11 → ZMod 5)
    rw [Module.finrank_fin_fun] at this; omega
  subst hn5; apply hne; rw [wedgePow_five_eq_zero_zmod5, AlternatingMap.wedge_zero_right]

/-! ### 3. Remark 4, Lemma 3.1, and Lemma 3.2 -/

/-- Oddness of the dimension of any finite-dimensional almost cosymplectic space (`Remark 4`). -/
theorem IsAlmostCosymplectic.odd_finrank {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {α : Dual K V} {ω : BilinForm K V} (h : IsAlmostCosymplectic α ω) :
    Odd (finrank K V) :=
  let ⟨n, _, _⟩ := odd_finrank_of_ne_zero_of_restrict h.isAlt h.alpha_ne_zero
    h.restrict_nondegenerate; ⟨n, by omega⟩

section RemarkFourAndIdeal
variable {K J : Type*} [Field K] [NonUnitalNonAssocCommRing J] [Module K J]
  {α : Dual K J} {ω : BilinForm K J}
/-- Equation `\label{der}` (Remark 4): `ω x (y * ξ) + ω y (x * ξ) = 0`. -/
theorem IsCosymplectic.omega_mul_reeb [FiniteDimensional K J] (h : IsCosymplectic α ω) (x y : J) :
    ω x (y * reebVector h.toIsAlmostCosymplectic) +
      ω y (x * reebVector h.toIsAlmostCosymplectic) = 0 := by
  have hc := h.omega_cyclic x y (reebVector h.toIsAlmostCosymplectic)
  rw [reebVector_omega_right, zero_add, mul_comm (reebVector _) x, ← h.isAlt.neg_eq x _,
    ← h.isAlt.neg_eq y _] at hc; rw [← neg_inj, neg_add, neg_zero]; exact hc
/-- Equation `\label{xinul}` (Remark 4): `ξ * ξ = 0`. -/
theorem IsCosymplectic.reebVector_mul_self [FiniteDimensional K J] (h : IsCosymplectic α ω) :
    reebVector h.toIsAlmostCosymplectic * reebVector h.toIsAlmostCosymplectic = 0 := by
  let ξ := reebVector h.toIsAlmostCosymplectic
  refine congrArg Subtype.val <| h.restrict_nondegenerate.1 ⟨ξ * ξ, h.alpha_mul ξ ξ⟩ fun y ↦ ?_
  have hm := h.omega_mul_reeb y.1 ξ
  rwa [reebVector_omega, add_zero, ← h.isAlt.neg_eq (ξ * ξ) y.1, neg_eq_zero] at hm
/-- Two-step nilpotency `ξ * (ξ * x) = 0` (`D_ξ^2 = 0`) whenever `char K ≠ 2`. -/
theorem IsCosymplectic.reebVector_mul_mul (h2 : (2 : K) ≠ 0) [IsJacobiJordan J]
    [FiniteDimensional K J] (h : IsCosymplectic α ω) (x : J) :
    reebVector h.toIsAlmostCosymplectic * (reebVector h.toIsAlmostCosymplectic * x) = 0 := by
  let ξ := reebVector h.toIsAlmostCosymplectic
  have h2m := IsJacobiJordan.two_smul_mul_mul_self_add ξ x
  rw [h.reebVector_mul_self, zero_mul, add_zero, mul_comm (ξ * x) ξ,
    ← Nat.cast_smul_eq_nsmul K] at h2m
  simpa [ξ, smul_smul, inv_mul_cancel₀ h2] using congrArg ((2 : K)⁻¹ • ·) h2m
/-- The ideal `ker α` of a cosymplectic JJ-algebra (`Lemma 3.1`). -/
def kerAlphaIdeal (h : IsCosymplectic α ω) : NonAssocAlgebra.Ideal K J :=
  NonAssocAlgebra.Ideal.ofMulMem (ker α) (fun a _ _ ↦ h.alpha_mul a _) (fun _ _ b ↦ h.alpha_mul _ b)
@[simp, grind =] theorem kerAlphaIdeal_toSubmodule (h : IsCosymplectic α ω) :
    (kerAlphaIdeal h).toSubmodule = ker α := by rfl
end RemarkFourAndIdeal

/-- Owned subtype wrapper for `ker α` when `α (x * y) = 0` for all `x, y : J`. -/
@[expose] def KerAlpha {K J : Type*} [Field K] [NonUnitalNonAssocCommRing J] [Module K J]
    (α : Dual K J) (_hα : ∀ x y : J, α (x * y) = 0) : Type _ := ker α
namespace KerAlpha
section Basic
variable {K J : Type*} [Field K] [NonUnitalNonAssocCommRing J] [Module K J]
  {α : Dual K J} {hα : ∀ x y : J, α (x * y) = 0}
local notation "KA" => KerAlpha α hα
/-- Construct an element of `KerAlpha α hα` from `x : J` with `α x = 0`. -/
def ofMem (x : J) (hx : α x = 0) : KA := (⟨x, hx⟩ : ker α)
/-- Underlying vector in `J` of `x : KerAlpha α hα`. -/ def val (x : KA) : J := (x : ker α).1
theorem alpha_val (x : KA) : α x.val = 0 := (x : ker α).2
@[simp, grind =] theorem val_ofMem (x : J) (hx : α x = 0) : (ofMem x hx : KA).val = x := by rfl
@[simp, grind =] theorem ofMem_val (x : KA) : ofMem x.val x.alpha_val = x := by rfl
@[ext] theorem ext {x y : KA} (h : x.val = y.val) : x = y := Subtype.ext h
instance instAddCommGroup : AddCommGroup KA := inferInstanceAs (AddCommGroup (ker α))
instance instModule : Module K KA := inferInstanceAs (Module K (ker α))
instance instMul : Mul KA where mul x y := ofMem (x.val * y.val) (hα x.val y.val)
@[simp, grind =] theorem val_zero : (0 : KA).val = 0 := by rfl
@[simp, grind =] theorem val_neg (x : KA) : (-x).val = -x.val := by rfl
@[simp, grind =] theorem val_add (x y : KA) : (x + y).val = x.val + y.val := by rfl
@[simp, grind =] theorem val_sub (x y : KA) : (x - y).val = x.val - y.val := by rfl
@[simp, grind =] theorem val_smul (r : K) (x : KA) : (r • x).val = r • x.val := by rfl
@[simp, grind =] theorem val_mul (x y : KA) : (x * y).val = x.val * y.val := by rfl
instance instNonUnitalNonAssocCommRing : NonUnitalNonAssocCommRing KA :=
  { left_distrib := fun _ _ _ ↦ ext <| by simp [mul_add],
    right_distrib := fun _ _ _ ↦ ext <| by simp [add_mul],
    zero_mul := fun _ ↦ ext <| by simp, mul_zero := fun _ ↦ ext <| by simp,
    mul_comm := fun _ _ ↦ ext <| by simp [mul_comm] }
instance instIsScalarTower [IsScalarTower K J J] : IsScalarTower K KA KA :=
  ⟨fun _ _ _ ↦ ext <| by simp [smul_mul_assoc]⟩
instance instSMulCommClass [SMulCommClass K J J] : SMulCommClass K KA KA :=
  ⟨fun _ _ _ ↦ ext <| by simp [mul_smul_comm]⟩
instance instIsJacobiJordan [IsJacobiJordan J] : IsJacobiJordan KA :=
  ⟨fun _ _ _ ↦ ext <| by simp [IsJacobiJordan.jacobi]⟩
/-- Canonical linear equivalence `KerAlpha α hα ≃ₗ[K] LinearMap.ker α`. -/
def toLinearEquiv : KA ≃ₗ[K] ker α := LinearEquiv.refl K (ker α)
@[simp, grind =] theorem toLinearEquiv_apply (x : KA) :
    toLinearEquiv x = ⟨x.val, x.alpha_val⟩ := by rfl
@[simp, grind =] theorem toLinearEquiv_symm_apply (y : ker α) :
    (toLinearEquiv (hα := hα)).symm y = ofMem y.1 y.2 := by rfl
instance instFiniteDimensional [FiniteDimensional K J] : FiniteDimensional K KA :=
  Module.Finite.equiv toLinearEquiv.symm
end Basic

section SymplecticAndReeb
variable {K J : Type*} [Field K] [NonUnitalNonAssocCommRing J] [Module K J]
  {α : Dual K J} {ω : BilinForm K J}
/-- Restricted alternating `2`-form `ω_h` on `KerAlpha α h.alpha_mul`. -/
def omegaKer (h : IsCosymplectic α ω) : BilinForm K (KerAlpha α h.alpha_mul) := LinearMap.mk₂ K
  (fun x y ↦ ω x.val y.val) (fun _ _ _ ↦ by simp [map_add]) (fun _ _ _ ↦ by simp [map_smul])
  (fun _ _ _ ↦ by simp [map_add]) (fun _ _ _ ↦ by simp [map_smul])
@[simp, grind =] theorem omegaKer_apply (h : IsCosymplectic α ω) (x y : KerAlpha α h.alpha_mul) :
    omegaKer h x y = ω x.val y.val := by rfl
/-- **Lemma 3.1**: `(ker α, ω_h)` is a symplectic Jacobi–Jordan algebra. -/
theorem isSymplectic_omegaKer (h : IsCosymplectic α ω) :
    IsSymplectic (omegaKer h) :=
  ⟨fun x ↦ h.isAlt x.val, nondegenerate_of_isAlt_separatingLeft (fun x ↦ h.isAlt x.val) fun x hx ↦
    toLinearEquiv.injective <| h.restrict_nondegenerate.1 (toLinearEquiv x) fun y ↦
      hx (toLinearEquiv.symm y), fun x y z ↦ h.omega_cyclic x.val y.val z.val⟩
/-- Endomorphism `D_ξ : ker α →ₗ[K] ker α` given by `x ↦ ξ * x`. -/
noncomputable def reebEnd [SMulCommClass K J J] [FiniteDimensional K J] (h : IsCosymplectic α ω) :
    KerAlpha α h.alpha_mul →ₗ[K] KerAlpha α h.alpha_mul :=
  { toFun := fun x ↦ ofMem (reebVector h.toIsAlmostCosymplectic * x.val) (h.alpha_mul _ _),
    map_add' := fun _ _ ↦ ext <| by simp [mul_add],
    map_smul' := fun _ _ ↦ ext <| by simp [mul_smul_comm] }
@[simp, grind =] theorem val_reebEnd [SMulCommClass K J J] [FiniteDimensional K J]
    (h : IsCosymplectic α ω) (x : KerAlpha α h.alpha_mul) :
    (reebEnd h x).val = reebVector h.toIsAlmostCosymplectic * x.val := by rfl
/-- `D_ξ` is an antiderivation of `ker α`. -/
theorem reebEnd_isAntiderivation [IsScalarTower K J J] [SMulCommClass K J J]
    [FiniteDimensional K J] [IsJacobiJordan J] (h : IsCosymplectic α ω) :
    IsAntiderivation (adjointRep K (KerAlpha α h.alpha_mul)) (reebEnd h) := fun x y ↦ ext <| by
  simpa [adjointRep_apply] using
    mulLeft_isAntiderivation (R := K) (reebVector h.toIsAlmostCosymplectic) x.val y.val
/-- `D_ξ^2 = 0` on `ker α` whenever `char K ≠ 2`. -/
theorem reebEnd_sq_eq_zero [SMulCommClass K J J] [FiniteDimensional K J] (h2 : (2 : K) ≠ 0)
    [IsJacobiJordan J] (h : IsCosymplectic α ω) (x : KerAlpha α h.alpha_mul) :
    reebEnd h (reebEnd h x) = 0 := ext <| by simpa using h.reebVector_mul_mul h2 x.val
/-- Self-adjointness of `D_ξ` with respect to `ω_h` (`ω_h (D_ξ x) y = ω_h x (D_ξ y)`). -/
theorem reebEnd_selfAdjoint [SMulCommClass K J J] [FiniteDimensional K J] (h : IsCosymplectic α ω)
    (x y : KerAlpha α h.alpha_mul) : omegaKer h (reebEnd h x) y = omegaKer h x (reebEnd h y) := by
  simp only [omegaKer_apply, val_reebEnd]; have hm := h.omega_mul_reeb x.val y.val
  rw [mul_comm y.val _, mul_comm x.val _, ← h.isAlt.neg_eq (reebVector _ * x.val) y.val] at hm
  exact (eq_of_add_neg_eq_zero hm).symm
/-- **Lemma 3.2**: `D_ξ` is an antiderivation of `(ker α, ⊙)`. -/
theorem reebEnd_isAntiderivation_symplecticProduct [IsScalarTower K J J] [SMulCommClass K J J]
    [FiniteDimensional K J] [IsJacobiJordan J] (h : IsCosymplectic α ω)
    (x y : KerAlpha α h.alpha_mul) :
    let odot := symplecticProduct (omegaKer h) (isSymplectic_omegaKer h).nondegenerate
    reebEnd h (odot x y) = -odot (reebEnd h x) y - odot x (reebEnd h y) := by
  intro odot; refine eq_of_sub_eq_zero ((isSymplectic_omegaKer h).nondegenerate.1 _ fun z ↦ ?_)
  have had := reebEnd_isAntiderivation h y z; simp only [adjointRep_apply] at had
  simp only [map_sub, map_neg, LinearMap.sub_apply, LinearMap.neg_apply]
  rw [reebEnd_selfAdjoint, JacobiJordan.apply_symplecticProduct,
    JacobiJordan.apply_symplecticProduct, reebEnd_selfAdjoint,
    JacobiJordan.apply_symplecticProduct, had, mul_comm z (reebEnd h y)]
  simp only [map_sub, map_neg]; ring
end SymplecticAndReeb
end KerAlpha

/-! ### 4. Proposition 3.1: induced right-skew-symmetric product on `J` -/

section PropThreeOne
variable {K J : Type*} [Field K] [NonUnitalNonAssocCommRing J] [Module K J]
  [IsScalarTower K J J] [SMulCommClass K J J] [FiniteDimensional K J]
  {α : Dual K J} {ω : BilinForm K J}
/-- The product `x *⊙ y` induced by the isomorphism `Ψ`. -/
noncomputable def cosymplecticProduct (h : IsAlmostCosymplectic α ω) : J →ₗ[K] J →ₗ[K] J :=
  LinearMap.mk₂ K (fun x y ↦ (LinearEquiv.ofBijective _ h.bijective_cosymplecticFlatPsi).symm
      ((cosymplecticFlatPsi α ω x).comp (LinearMap.mulLeft K y)))
    (fun _ _ _ ↦ by rw [← map_add]; congr 1; ext z; simp [map_add])
    (fun _ _ _ ↦ by rw [← map_smul]; congr 1; ext z; simp [map_smul]; ring)
    (fun _ _ _ ↦ by rw [← map_add]; congr 1; ext z; simp [add_mul, map_add]; ring)
    (fun _ _ _ ↦ by rw [← map_smul]; congr 1; ext z; simp [smul_mul_assoc, map_smul]; ring)
theorem cosymplecticFlatPsi_cosymplecticProduct (h : IsAlmostCosymplectic α ω) (x y z : J) :
    cosymplecticFlatPsi α ω (cosymplecticProduct h x y) z = cosymplecticFlatPsi α ω x (y * z) :=
  LinearMap.congr_fun ((LinearEquiv.ofBijective (cosymplecticFlatPsi α ω)
    h.bijective_cosymplecticFlatPsi).apply_symm_apply _) z
/-- **Proposition 3.1(1)**: for `x, y ∈ ker α`, `x *⊙ y = x ⊙ y + ω(x, y·ξ) ξ`. -/
theorem cosymplecticProduct_ker_apply (h : IsCosymplectic α ω)
    (x y : KerAlpha α h.alpha_mul) : cosymplecticProduct h.toIsAlmostCosymplectic x.val y.val =
      (symplecticProduct (KerAlpha.omegaKer h) (KerAlpha.isSymplectic_omegaKer h).nondegenerate
        x y).val + ω x.val (y.val * reebVector h.toIsAlmostCosymplectic) •
        reebVector h.toIsAlmostCosymplectic := by
  apply h.toIsAlmostCosymplectic.injective_cosymplecticFlatPsi; ext z
  let ξ := reebVector h.toIsAlmostCosymplectic
  let zK : KerAlpha α h.alpha_mul := KerAlpha.ofMem (z - α z • ξ) (by simp [ξ])
  have hz : z = α z • ξ + zK.val := by simp [zK]
  have hsym := JacobiJordan.apply_symplecticProduct (KerAlpha.omegaKer h)
    (KerAlpha.isSymplectic_omegaKer h).nondegenerate x y zK
  simp only [KerAlpha.omegaKer_apply, KerAlpha.val_mul] at hsym
  suffices α z * ω x.val (y.val * ξ) + ω x.val (y.val * zK.val) =
      ω (symplecticProduct (KerAlpha.omegaKer h)
        (KerAlpha.isSymplectic_omegaKer h).nondegenerate x y).val zK.val +
      ω x.val (y.val * ξ) * α z by
    rw [cosymplecticFlatPsi_cosymplecticProduct]; conv_lhs => rw [hz]
    conv_rhs => rw [hz]
    simpa [ξ, KerAlpha.alpha_val, mul_add, mul_smul_comm]
  rw [hsym]; ring
/-- **Proposition 3.1(2a)**: `x *⊙ ξ = x * ξ`. -/
theorem cosymplecticProduct_reeb_right (h : IsCosymplectic α ω) (x : J) :
    cosymplecticProduct h.toIsAlmostCosymplectic x (reebVector h.toIsAlmostCosymplectic) =
      x * reebVector h.toIsAlmostCosymplectic := by
  apply h.toIsAlmostCosymplectic.injective_cosymplecticFlatPsi; ext z
  suffices ω x (reebVector h.toIsAlmostCosymplectic * z) =
      ω (x * reebVector h.toIsAlmostCosymplectic) z by
    rw [cosymplecticFlatPsi_cosymplecticProduct]; simpa [h.alpha_mul]
  have hm := h.omega_mul_reeb x z
  rw [mul_comm z _, ← h.isAlt.neg_eq (x * reebVector _) z] at hm; exact eq_of_add_neg_eq_zero hm
/-- **Proposition 3.1(2b)**: `ξ *⊙ y = 0`. -/
theorem cosymplecticProduct_reeb_left (h : IsCosymplectic α ω) (y : J) :
    cosymplecticProduct h.toIsAlmostCosymplectic (reebVector h.toIsAlmostCosymplectic) y = 0 := by
  apply h.toIsAlmostCosymplectic.injective_cosymplecticFlatPsi; ext z
  rw [cosymplecticFlatPsi_cosymplecticProduct]; simp [h.alpha_mul]
/-- Admissibility identity `x *⊙ y + y *⊙ x = x * y`. -/
theorem cosymplecticProduct_add_swap (h : IsCosymplectic α ω) (x y : J) :
    cosymplecticProduct h.toIsAlmostCosymplectic x y +
      cosymplecticProduct h.toIsAlmostCosymplectic y x = x * y := by
  apply h.toIsAlmostCosymplectic.injective_cosymplecticFlatPsi; ext z
  suffices ω x (y * z) + ω y (x * z) = ω (x * y) z by
    rw [map_add, LinearMap.add_apply, cosymplecticFlatPsi_cosymplecticProduct,
      cosymplecticFlatPsi_cosymplecticProduct]; simpa [h.alpha_mul]
  rw [← h.isAlt.neg_eq (y * z) x, mul_comm x z, ← h.isAlt.neg_eq (z * x) y]
  linear_combination -h.omega_cyclic x y z
/-- Right-skew-symmetry of `cosymplecticProduct` on `J`. -/
theorem cosymplecticProduct_right_skew [IsJacobiJordan J] (h : IsCosymplectic α ω) (x y z : J) :
    let prod := cosymplecticProduct h.toIsAlmostCosymplectic
    (prod x (prod y z) + prod (prod x y) z) + (prod x (prod z y) + prod (prod x z) y) = 0 := by
  intro prod; apply h.toIsAlmostCosymplectic.injective_cosymplecticFlatPsi; ext w
  rw [show (prod x (prod y z) + prod (prod x y) z) + (prod x (prod z y) + prod (prod x z) y) =
    prod x (y * z) + prod (prod x y) z + prod (prod x z) y by
      rw [← cosymplecticProduct_add_swap h y z, map_add]; abel]
  dsimp only [prod]; simp only [map_add, LinearMap.add_apply,
    cosymplecticFlatPsi_cosymplecticProduct]
  have hjac := IsJacobiJordan.jacobi y z w
  rw [mul_comm (z * w) y, mul_comm (w * y) z, mul_comm w y] at hjac
  rw [← map_add (cosymplecticFlatPsi α ω x), ← map_add (cosymplecticFlatPsi α ω x), hjac]
  simp only [map_zero, LinearMap.zero_apply]
end PropThreeOne

/-- Owned wrapper equipping `J` with `cosymplecticProduct h`. -/
@[expose] def CosymplecticSkew {K J : Type*} [Field K] [NonUnitalNonAssocCommRing J] [Module K J]
    {α : Dual K J} {ω : BilinForm K J} (_h : IsCosymplectic α ω) : Type _ := J
namespace CosymplecticSkew
section Basic
variable {K J : Type*} [Field K] [NonUnitalNonAssocCommRing J] [Module K J]
  {α : Dual K J} {ω : BilinForm K J} {h : IsCosymplectic α ω}
local notation "CS" => CosymplecticSkew h
/-- Canonical equivalence `J ≃ CosymplecticSkew h`. -/ def of : J ≃ CS := Equiv.refl J
/-- Underlying vector in `J`. -/ def val (x : CS) : J := (of (h := h)).symm x
@[simp, grind =] theorem val_of (x : J) : (of x : CS).val = x := by rfl
@[simp, grind =] theorem of_val (x : CS) : of x.val = x := by rfl
@[ext] theorem ext {x y : CS} (hxy : x.val = y.val) : x = y := (of (h := h)).symm.injective hxy
instance instAddCommGroup : AddCommGroup CS := inferInstanceAs (AddCommGroup J)
instance instModule : Module K CS := inferInstanceAs (Module K J)
@[simp, grind =] theorem val_zero : (0 : CS).val = 0 := by rfl
@[simp, grind =] theorem val_add (x y : CS) : (x + y).val = x.val + y.val := by rfl
@[simp, grind =] theorem val_smul (r : K) (x : CS) : (r • x).val = r • x.val := by rfl
end Basic
section Ring
variable {K J : Type*} [Field K] [NonUnitalNonAssocCommRing J] [Module K J]
  [IsScalarTower K J J] [SMulCommClass K J J] [FiniteDimensional K J]
  {α : Dual K J} {ω : BilinForm K J} {h : IsCosymplectic α ω}
local notation "CS" => CosymplecticSkew h
noncomputable instance instMul : Mul CS where
  mul x y := of (cosymplecticProduct h.toIsAlmostCosymplectic x.val y.val)
@[simp, grind =] theorem val_mul (x y : CS) :
    (x * y).val = cosymplecticProduct h.toIsAlmostCosymplectic x.val y.val := by rfl
noncomputable instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing CS :=
  { left_distrib := fun _ _ _ ↦ ext <| by simp [map_add],
    right_distrib := fun _ _ _ ↦ ext <| by simp [map_add],
    zero_mul := fun _ ↦ ext <| by simp, mul_zero := fun _ ↦ ext <| by simp }
instance instIsScalarTower : IsScalarTower K CS CS := ⟨fun _ _ _ ↦ ext <| by simp⟩
instance instSMulCommClass : SMulCommClass K CS CS := ⟨fun _ _ _ ↦ ext <| by simp⟩
/-- **Proposition 3.1(3)**: `(J, *⊙)` is a right-skew-symmetric algebra. -/
theorem isRightSkewSymmetric [IsJacobiJordan J] (h : IsCosymplectic α ω) :
    IsRightSkewSymmetric (CosymplecticSkew h) := (isRightSkewSymmetric_def _).2 fun x y z ↦
  ext <| by simpa [antiAssociator_def] using cosymplecticProduct_right_skew h x.val y.val z.val
/-- `(J, *⊙)` is an admissible Jacobi–Jordan algebra (`Symmetrized` gives `J`). -/
theorem isAdmissibleJJ [IsJacobiJordan J] (h : IsCosymplectic α ω) :
    IsAdmissibleJJ (CosymplecticSkew h) := (isRightSkewSymmetric h).isAdmissibleJJ
/-- Jacobi–Jordan algebra isomorphism `Symmetrized (CosymplecticSkew h) ≃ J`. -/
def symmetrizedEquiv (h : IsCosymplectic α ω) :
    JacobiJordanEquiv K (Symmetrized (CosymplecticSkew h)) J :=
  { toFun := fun x ↦ x.toSym.val, invFun := fun x ↦ Symmetrized.ofSym (of x),
    left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by simp, map_add' := fun _ _ ↦ by simp,
    map_smul' := fun _ _ ↦ by simp,
    map_mul' := fun x y ↦ by simpa using cosymplecticProduct_add_swap h x.toSym.val y.toSym.val }
@[simp, grind =] theorem symmetrizedEquiv_apply (h : IsCosymplectic α ω)
    (x : Symmetrized (CosymplecticSkew h)) : symmetrizedEquiv h x = x.toSym.val := by rfl
@[simp, grind =] theorem symmetrizedEquiv_symm_apply (h : IsCosymplectic α ω) (x : J) :
    (symmetrizedEquiv h).symm x = Symmetrized.ofSym (of x) := by rfl
/-- Ring isomorphism `Symmetrized (CosymplecticSkew h) ≃+* J`. -/
noncomputable def symmetrizedRingEquiv (h : IsCosymplectic α ω) :
    Symmetrized (CosymplecticSkew h) ≃+* J :=
  ⟨(symmetrizedEquiv h).toEquiv, map_mul (symmetrizedEquiv h), map_add (symmetrizedEquiv h)⟩
@[simp, grind =] theorem symmetrizedRingEquiv_apply (h : IsCosymplectic α ω)
    (x : Symmetrized (CosymplecticSkew h)) : symmetrizedRingEquiv h x = x.toSym.val := by rfl
@[simp, grind =] theorem symmetrizedRingEquiv_symm_apply (h : IsCosymplectic α ω) (x : J) :
    (symmetrizedRingEquiv h).symm x = Symmetrized.ofSym (of x) := by rfl
end Ring
end CosymplecticSkew

/-! ### 5. Theorem 3.1, Proposition 3.2, and Proposition 3.3 -/

/-- Cosymplectic extension `K × H` (`⟨ξ⟩ ⊕ H`) with `ξ * x = D x`, `ξ^2 = 0`, `x * y ∈ H`. -/
@[expose] def CosymplecticExtension (K H : Type*) [Field K] [NonUnitalNonAssocCommRing H]
    [Module K H] (_D : H →ₗ[K] H) : Type _ := K × H
namespace CosymplecticExtension
/-- Canonical equivalence `K × H ≃ CosymplecticExtension K H D`. -/
def ofProd (K H : Type*) [Field K] [NonUnitalNonAssocCommRing H] [Module K H] (D : H →ₗ[K] H) :
    K × H ≃ CosymplecticExtension K H D := Equiv.refl (K × H)
section Basic
variable {K H : Type*} [Field K] [NonUnitalNonAssocCommRing H] [Module K H] {D : H →ₗ[K] H}
local notation "CE" => CosymplecticExtension K H D
/-- Unwrap `CE` to `K × H`. -/ def toProd (u : CE) : K × H := (ofProd K H D).symm u
@[simp, grind =] theorem toProd_ofProd (p : K × H) : (ofProd K H D p).toProd = p := by rfl
@[simp, grind =] theorem ofProd_toProd (u : CE) : ofProd K H D u.toProd = u := by rfl
@[ext] theorem ext {u v : CE} (h : u.toProd = v.toProd) : u = v := (ofProd K H D).symm.injective h
instance instAddCommGroup : AddCommGroup CE := inferInstanceAs (AddCommGroup (K × H))
instance instModule : Module K CE := inferInstanceAs (Module K (K × H))
instance instMul : Mul CE where
  mul u v := ofProd K H D
    (0, u.toProd.2 * v.toProd.2 + u.toProd.1 • D v.toProd.2 + v.toProd.1 • D u.toProd.2)
@[simp, grind =] theorem toProd_zero : (0 : CE).toProd = 0 := by rfl
@[simp, grind =] theorem toProd_add (u v : CE) : (u + v).toProd = u.toProd + v.toProd := by rfl
@[simp, grind =] theorem toProd_smul (r : K) (u : CE) : (r • u).toProd = r • u.toProd := by rfl
@[simp, grind =] theorem toProd_mul (u v : CE) : (u * v).toProd =
    (0, u.toProd.2 * v.toProd.2 + u.toProd.1 • D v.toProd.2 + v.toProd.1 • D u.toProd.2) := by rfl
instance instNonUnitalNonAssocCommRing : NonUnitalNonAssocCommRing CE :=
  { left_distrib := fun _ _ _ ↦ ext <| Prod.ext (by simp)
      (by simp [mul_add, smul_add, add_smul]; abel),
    right_distrib := fun _ _ _ ↦ ext <| Prod.ext (by simp)
      (by simp [add_mul, smul_add, add_smul]; abel),
    zero_mul := fun _ ↦ ext <| by simp, mul_zero := fun _ ↦ ext <| by simp,
    mul_comm := fun _ _ ↦ ext <| Prod.ext (by simp) (by simp [mul_comm]; abel) }
instance instIsScalarTower [IsScalarTower K H H] : IsScalarTower K CE CE := ⟨fun r _ _ ↦ ext <|
  Prod.ext (by simp) (by simp [smul_mul_assoc, smul_add, smul_smul, mul_comm _ r])⟩
instance instSMulCommClass [SMulCommClass K H H] : SMulCommClass K CE CE := ⟨fun r _ _ ↦ ext <|
  Prod.ext (by simp) (by simp [mul_smul_comm, smul_add, smul_smul, mul_comm _ r])⟩
/-- Linear equivalence `CE ≃ₗ[K] K × H`. -/ def toLinearEquiv : CE ≃ₗ[K] K × H :=
  { toFun := toProd, invFun := ofProd K H D, left_inv := fun _ ↦ rfl,
    right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
@[simp, grind =] theorem toLinearEquiv_apply (u : CE) : toLinearEquiv u = u.toProd := by rfl
@[simp, grind =] theorem toLinearEquiv_symm_apply (p : K × H) :
    (toLinearEquiv.symm p : CE) = ofProd K H D p := by rfl
instance instFiniteDimensional [FiniteDimensional K H] : FiniteDimensional K CE :=
  Module.Finite.equiv toLinearEquiv.symm
/-- Canonical inclusion `H →ₗ[K] CE` sending `x ↦ (0, x)`. -/ def inl : H →ₗ[K] CE :=
  ⟨⟨fun x ↦ ofProd K H D (0, x), fun _ _ ↦ ext (by simp)⟩, fun _ _ ↦ ext (by simp)⟩
@[simp, grind =] theorem toProd_inl (x : H) : (inl x : CE).toProd = (0, x) := by rfl
/-- Reeb generator `ξ = (1, 0)`. -/ def xiVec : CE := ofProd K H D (1, 0)
@[simp, grind =] theorem toProd_xiVec : (xiVec : CE).toProd = (1, 0) := by rfl
@[simp, grind =] theorem inl_mul_inl (x y : H) : (inl x : CE) * inl y = inl (x * y) := by
  ext <;> simp
@[simp, grind =] theorem xiVec_mul_inl (x : H) : (xiVec : CE) * inl x = inl (D x) := by ext <;> simp
@[simp, grind =] theorem inl_mul_xiVec (x : H) : inl x * (xiVec : CE) = inl (D x) := by ext <;> simp
@[simp, grind =] theorem xiVec_mul_xiVec : (xiVec : CE) * xiVec = 0 := by ext <;> simp
theorem decompose (u : CE) : u = u.toProd.1 • xiVec + inl u.toProd.2 := by ext <;> simp
/-- Canonical `2`-form `((c₁, x₁), (c₂, x₂)) ↦ ω_H x₁ x₂` on `CE`. -/
def extOmega (ωH : BilinForm K H) : BilinForm K CE := LinearMap.mk₂ K
  (fun u v ↦ ωH u.toProd.2 v.toProd.2) (fun _ _ _ ↦ by simp [map_add])
  (fun _ _ _ ↦ by simp [map_smul]) (fun _ _ _ ↦ by simp [map_add]) (fun _ _ _ ↦ by simp [map_smul])
@[simp, grind =] theorem extOmega_apply (ωH : BilinForm K H) (u v : CE) :
    extOmega (D := D) ωH u v = ωH u.toProd.2 v.toProd.2 := by rfl
end Basic

/-- Canonical `1`-form `(c, x) ↦ c` on `CosymplecticExtension K H D`. -/
def extAlpha (K H : Type*) [Field K] [NonUnitalNonAssocCommRing H] [Module K H]
    (D : H →ₗ[K] H) : Dual K (CosymplecticExtension K H D) :=
  ⟨⟨fun u ↦ u.toProd.1, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
@[simp, grind =] theorem extAlpha_apply {K H : Type*} [Field K] [NonUnitalNonAssocCommRing H]
    [Module K H] {D : H →ₗ[K] H} (u : CosymplecticExtension K H D) :
    extAlpha K H D u = u.toProd.1 := by rfl

section Characterization
variable {K H : Type*} [Field K] [NonUnitalNonAssocCommRing H] [Module K H] {D : H →ₗ[K] H}
local notation "CE" => CosymplecticExtension K H D
/-- Characterization of when `CosymplecticExtension K H D` is Jacobi–Jordan (`char ≠ 2`). -/
theorem isJacobiJordan_iff [IsScalarTower K H H] [SMulCommClass K H H] (h2 : (2 : K) ≠ 0) :
    IsJacobiJordan CE ↔
      IsJacobiJordan H ∧ IsAntiderivation (adjointRep K H) D ∧ ∀ x : H, D (D x) = 0 := by
  rw [_root_.isJacobiJordan_iff, _root_.isJacobiJordan_iff]
  refine ⟨fun hJJ ↦ ⟨fun x y z ↦ ?_, fun x y ↦ ?_, fun x ↦ ?_⟩, fun ⟨hH, hD, hD2⟩ u v w ↦ ?_⟩
  · simpa using congrArg (fun z : CE ↦ z.toProd.2) (hJJ (inl x) (inl y) (inl z))
  · have h0 : D (x * y) + y * D x + x * D y = 0 := by
      simpa [mul_comm (D x) y, mul_comm (D y) x, add_comm, add_assoc] using
        congrArg (·.toProd.2) (hJJ xiVec (inl x) (inl y))
    simp only [adjointRep_apply]; rw [← sub_zero (D (x * y)), ← h0]; abel
  · have h0 : (2 : K) • D (D x) = 0 := by
      simpa [two_smul] using congrArg (·.toProd.2) (hJJ xiVec xiVec (inl x))
    exact (smul_eq_zero.mp h0).resolve_left h2
  · let a := u.toProd.1; let b := v.toProd.1; let c := w.toProd.1
    let x := u.toProd.2; let y := v.toProd.2; let z := w.toProd.2
    have hs (r : K) (p q : H) : r • D (p * q) + r • (D p * q) + r • (D q * p) = 0 := by
      have had := hD p q; simp only [adjointRep_apply] at had
      rw [← smul_add, ← smul_add, show D (p * q) + D p * q + D q * p = 0 by
        rw [had, mul_comm (D p) q, mul_comm (D q) p]; abel, smul_zero]
    refine ext <| Prod.ext (by simp) ?_
    rw [show ((u * v) * w + (v * w) * u + (w * u) * v).toProd.2 = ((x * y) * z + (y * z) * x +
        (z * x) * y) + (a • D (y * z) + a • (D y * z) + a • (D z * y)) + (b • D (z * x) +
        b • (D z * x) + b • (D x * z)) + (c • D (x * y) + c • (D x * y) + c • (D y * x)) by
      simp [toProd_add, toProd_mul, add_mul, smul_mul_assoc, hD2]; abel,
      hH, hs, hs, hs, add_zero, add_zero, add_zero]; rfl
/-- `CosymplecticExtension K H D` carries the cosymplectic structure `(extAlpha, extOmega ωH)`. -/
theorem isCosymplectic_extAlpha_extOmega {ωH : BilinForm K H} (hωH : IsSymplectic ωH)
    (hD_sa : ∀ x y : H, ωH (D x) y = ωH x (D y)) :
    IsCosymplectic (extAlpha K H D) (extOmega (D := D) ωH) := by
  have halt : (extOmega (D := D) ωH).IsAlt := fun u ↦ hωH.isAlt u.toProd.2
  have hα : extAlpha K H D ≠ 0 := fun h0 ↦ by simpa using LinearMap.congr_fun h0 xiVec
  have hnd : ((extOmega (D := D) ωH).restrict (ker (extAlpha K H D))).Nondegenerate :=
    nondegenerate_of_isAlt_separatingLeft (fun u ↦ halt u.1) fun u hu ↦
      Subtype.ext <| ext <| Prod.ext (LinearMap.mem_ker.mp u.2)
        (hωH.nondegenerate.1 u.1.toProd.2 fun y ↦ hu ⟨inl y, by simp [LinearMap.mem_ker]⟩)
  refine ⟨⟨halt, hα, hnd⟩, fun _ _ ↦ by simp, fun u v w ↦ ?_⟩; simp [toProd_mul]
  have hskew (a b : H) : ωH (D a) b + ωH (D b) a = 0 := by
    rw [hD_sa a b, ← hωH.isAlt.neg_eq (D b) a]; ring
  linear_combination hωH.cyclic_mul u.toProd.2 v.toProd.2 w.toProd.2 +
    u.toProd.1 * hskew v.toProd.2 w.toProd.2 + v.toProd.1 * hskew u.toProd.2 w.toProd.2 +
    w.toProd.1 * hskew u.toProd.2 v.toProd.2
end Characterization
end CosymplecticExtension

section TheoremThreeOne
open CosymplecticExtension (extAlpha extOmega ofProd toProd inl xiVec toProd_mul
  isCosymplectic_extAlpha_extOmega)
variable {K J : Type*} [Field K] [NonUnitalNonAssocCommRing J] [Module K J]
  [IsScalarTower K J J] [SMulCommClass K J J] [FiniteDimensional K J]
/-- **Theorem 3.1 (forward)**:
`(J, α, ω) ≃ CosymplecticExtension K (ker α) D_ξ`. -/
noncomputable def equivCosymplecticExtension {α : Dual K J} {ω : BilinForm K J}
    (h : IsCosymplectic α ω) : CosymplecticEquiv (extAlpha K (KerAlpha α h.alpha_mul)
      (KerAlpha.reebEnd h)) (extOmega (D := KerAlpha.reebEnd h) (KerAlpha.omegaKer h)) α ω :=
  { toFun := fun u ↦ (toProd u).1 • reebVector h.toIsAlmostCosymplectic + (toProd u).2.val,
    invFun := fun x ↦ ofProd K (KerAlpha α h.alpha_mul) (KerAlpha.reebEnd h)
      (α x, KerAlpha.ofMem (x - α x • reebVector h.toIsAlmostCosymplectic) (by simp)),
    left_inv := fun u ↦ CosymplecticExtension.ext <| Prod.ext
      (by simp [(toProd u).2.alpha_val]) (KerAlpha.ext <| by simp [(toProd u).2.alpha_val]),
    right_inv := fun _ ↦ by simp, map_add' := fun _ _ ↦ by simp [add_smul]; abel,
    map_smul' := fun _ _ ↦ by simp [smul_add, smul_smul],
    map_mul' := fun u v ↦ by
      simp only [toProd_mul, KerAlpha.val_add, KerAlpha.val_mul, KerAlpha.val_smul,
        KerAlpha.val_reebEnd, zero_smul, zero_add]
      rw [add_mul, mul_add, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
        h.reebVector_mul_self]; simp only [smul_zero, zero_add]
      rw [mul_comm (toProd u).2.val (reebVector _)]; abel,
    map_alpha' := fun u ↦ by simp [(toProd u).2.alpha_val], map_omega' := fun _ _ ↦ by simp }
@[simp, grind =] theorem equivCosymplecticExtension_apply {α : Dual K J} {ω : BilinForm K J}
    (h : IsCosymplectic α ω)
    (u : CosymplecticExtension K (KerAlpha α h.alpha_mul) (KerAlpha.reebEnd h)) :
    equivCosymplecticExtension h u =
      (toProd u).1 • reebVector h.toIsAlmostCosymplectic + (toProd u).2.val := by rfl
@[simp, grind =] theorem equivCosymplecticExtension_symm_apply {α : Dual K J}
    {ω : BilinForm K J} (h : IsCosymplectic α ω) (x : J) :
    (equivCosymplecticExtension h).symm x = ofProd K (KerAlpha α h.alpha_mul)
      (KerAlpha.reebEnd h)
      (α x, KerAlpha.ofMem (x - α x • reebVector h.toIsAlmostCosymplectic) (by simp)) :=
  EquivLike.injective (equivCosymplecticExtension h) <| by
    rw [CosymplecticEquiv.apply_symm_apply, equivCosymplecticExtension_apply]; simp
/-- **Theorem 3.1 (converse)**:
kernel of `CosymplecticExtension` is `≃ (H, ω_H)`. -/
def kerAlphaEquivOfExtension {H : Type*} [NonUnitalNonAssocCommRing H] [Module K H]
    {ωH : BilinForm K H} (hωH : IsSymplectic ωH) {D : H →ₗ[K] H}
    (hD_sa : ∀ x y : H, ωH (D x) y = ωH x (D y)) :
    let hE := isCosymplectic_extAlpha_extOmega (D := D) hωH hD_sa
    SymplecticEquiv (KerAlpha.omegaKer hE) ωH :=
  { toFun := fun u ↦ (toProd u.val).2, invFun := fun x ↦ KerAlpha.ofMem (inl x) rfl,
    left_inv := fun u ↦ KerAlpha.ext <| CosymplecticExtension.ext <|
      Prod.ext (LinearMap.mem_ker.mp u.alpha_val).symm rfl,
    right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    map_bilin' := fun _ _ ↦ rfl, map_mul' := fun u v ↦ by
      simp [show (toProd u.val).1 = 0 from u.alpha_val,
        show (toProd v.val).1 = 0 from v.alpha_val] }
@[simp, grind =] theorem kerAlphaEquivOfExtension_apply {H : Type*}
    [NonUnitalNonAssocCommRing H] [Module K H] {ωH : BilinForm K H} (hωH : IsSymplectic ωH)
    {D : H →ₗ[K] H} (hD_sa : ∀ x y : H, ωH (D x) y = ωH x (D y))
    (u : KerAlpha (extAlpha K H D)
      (isCosymplectic_extAlpha_extOmega (D := D) hωH hD_sa).alpha_mul) :
    kerAlphaEquivOfExtension hωH hD_sa u = (toProd u.val).2 := by rfl
@[simp, grind =] theorem kerAlphaEquivOfExtension_symm_apply {H : Type*}
    [NonUnitalNonAssocCommRing H] [Module K H] {ωH : BilinForm K H} (hωH : IsSymplectic ωH)
    {D : H →ₗ[K] H} (hD_sa : ∀ x y : H, ωH (D x) y = ωH x (D y)) (x : H) :
    (kerAlphaEquivOfExtension hωH hD_sa).symm x = KerAlpha.ofMem (inl x) (by simp) :=
  EquivLike.injective (kerAlphaEquivOfExtension hωH hD_sa) <| by
    rw [SymplecticEquiv.apply_symm_apply, kerAlphaEquivOfExtension_apply]; simp
/-- The symplectic isomorphism `kerAlphaEquivOfExtension` intertwines `reebEnd` with `D`. -/
theorem kerAlphaEquivOfExtension_reebEnd {H : Type*} [NonUnitalNonAssocCommRing H] [Module K H]
    [FiniteDimensional K H] [SMulCommClass K H H]
    {ωH : BilinForm K H} (hωH : IsSymplectic ωH) {D : H →ₗ[K] H}
    (hD_sa : ∀ x y : H, ωH (D x) y = ωH x (D y)) (u : KerAlpha (extAlpha K H D)
      (isCosymplectic_extAlpha_extOmega (D := D) hωH hD_sa).alpha_mul) :
    kerAlphaEquivOfExtension hωH hD_sa
      (KerAlpha.reebEnd (isCosymplectic_extAlpha_extOmega (D := D) hωH hD_sa) u) =
      D (kerAlphaEquivOfExtension hωH hD_sa u) := by
  have hE := isCosymplectic_extAlpha_extOmega (D := D) hωH hD_sa
  have hreeb : reebVector hE.toIsAlmostCosymplectic = xiVec :=
    (eq_reebVector_of_alpha_of_omega hE.toIsAlmostCosymplectic rfl fun y ↦ by simp).symm
  change (toProd (reebVector hE.toIsAlmostCosymplectic * u.val)).2 = D (toProd u.val).2
  rw [hreeb]; simp
end TheoremThreeOne

/-- **Remark 6**: every cosymplectic isomorphism sends the Reeb vector to the Reeb vector. -/
theorem CosymplecticEquiv.map_reeb {K J₁ J₂ : Type*} [Field K]
    [NonUnitalNonAssocCommRing J₁] [Module K J₁] [FiniteDimensional K J₁]
    [NonUnitalNonAssocCommRing J₂] [Module K J₂] [FiniteDimensional K J₂]
    {α₁ : Dual K J₁} {ω₁ : BilinForm K J₁} {α₂ : Dual K J₂} {ω₂ : BilinForm K J₂}
    (e : CosymplecticEquiv α₁ ω₁ α₂ ω₂) (h₁ : IsAlmostCosymplectic α₁ ω₁) :
    e (reebVector h₁) = reebVector ((e.isAlmostCosymplectic_iff).1 h₁) :=
  eq_reebVector_of_alpha_of_omega _ (by simp) fun y ↦ by
    rw [← e.apply_symm_apply y, e.map_omega, reebVector_omega]

section PropThreeTwo
open CosymplecticExtension (extAlpha extOmega ofProd toProd_mul)
/-- **Prop. 3.2**: cosymplectic equiv iff symplectic equiv intertwining `D_ξ`. -/
theorem cosymplecticEquiv_iff_symplecticEquiv {K J₁ J₂ : Type*} [Field K]
    [NonUnitalNonAssocCommRing J₁] [Module K J₁] [IsScalarTower K J₁ J₁] [SMulCommClass K J₁ J₁]
    [FiniteDimensional K J₁] [NonUnitalNonAssocCommRing J₂] [Module K J₂]
    [IsScalarTower K J₂ J₂] [SMulCommClass K J₂ J₂] [FiniteDimensional K J₂]
    {α₁ : Dual K J₁} {ω₁ : BilinForm K J₁} {α₂ : Dual K J₂} {ω₂ : BilinForm K J₂}
    (h₁ : IsCosymplectic α₁ ω₁) (h₂ : IsCosymplectic α₂ ω₂) :
    Nonempty (CosymplecticEquiv α₁ ω₁ α₂ ω₂) ↔
      ∃ φ : SymplecticEquiv (KerAlpha.omegaKer h₁) (KerAlpha.omegaKer h₂),
        ∀ x, φ (KerAlpha.reebEnd h₁ x) = KerAlpha.reebEnd h₂ (φ x) := by
  refine ⟨fun ⟨e⟩ ↦ ⟨{
    toFun := fun x ↦ KerAlpha.ofMem (e x.val) (by simp [e.map_alpha, x.alpha_val]),
    invFun := fun y ↦ KerAlpha.ofMem (e.symm y.val) (by simp [e.symm.map_alpha, y.alpha_val]),
    left_inv := fun _ ↦ KerAlpha.ext (by simp), right_inv := fun _ ↦ KerAlpha.ext (by simp),
    map_add' := fun _ _ ↦ KerAlpha.ext (by simp), map_smul' := fun _ _ ↦ KerAlpha.ext (by simp),
    map_mul' := fun _ _ ↦ KerAlpha.ext (by simp [map_mul]), map_bilin' := fun _ _ ↦ by simp },
    fun x ↦ KerAlpha.ext <| by
      change e (reebVector _ * x.val) = reebVector _ * e x.val
      rw [map_mul, e.map_reeb h₁.toIsAlmostCosymplectic]⟩, fun ⟨φ, hφ⟩ ↦ ?_⟩
  let eExt : CosymplecticEquiv (extAlpha K (KerAlpha α₁ h₁.alpha_mul) (KerAlpha.reebEnd h₁))
      (extOmega (D := KerAlpha.reebEnd h₁) (KerAlpha.omegaKer h₁))
      (extAlpha K (KerAlpha α₂ h₂.alpha_mul) (KerAlpha.reebEnd h₂))
      (extOmega (D := KerAlpha.reebEnd h₂) (KerAlpha.omegaKer h₂)) :=
    { toFun := fun u ↦ ofProd K _ _ (u.toProd.1, φ u.toProd.2),
      invFun := fun v ↦ ofProd K _ _ (v.toProd.1, φ.symm v.toProd.2),
      left_inv := fun u ↦ CosymplecticExtension.ext <| Prod.ext rfl (φ.symm_apply_apply _),
      right_inv := fun v ↦ CosymplecticExtension.ext <| Prod.ext rfl (φ.apply_symm_apply _),
      map_add' := fun _ _ ↦ CosymplecticExtension.ext <| Prod.ext rfl (map_add φ _ _),
      map_smul' := fun _ _ ↦ CosymplecticExtension.ext <| Prod.ext rfl (map_smul φ _ _),
      map_mul' := fun _ _ ↦ CosymplecticExtension.ext <| Prod.ext rfl (by simp [toProd_mul, hφ]),
      map_alpha' := fun _ ↦ rfl, map_omega' := fun u v ↦ φ.map_bilin u.toProd.2 v.toProd.2 }
  exact ⟨((equivCosymplecticExtension h₁).symm.trans eExt).trans (equivCosymplecticExtension h₂)⟩
end PropThreeTwo

/-- Induced `2`-form `Ω = ω + α ∧ e^*` on the trivial central extension `J ⊕ ⟨e⟩`. -/
def directSumOmega {K J : Type*} [CommRing K] [NonUnitalNonAssocCommRing J] [Module K J]
    (α : Dual K J) (ω : BilinForm K J) :
    BilinForm K (CentralExt K J (0 : BilinForm K J) ⟨fun _ _ ↦ rfl⟩) :=
  LinearMap.mk₂ K
    (fun u v ↦ ω u.toProd.1 v.toProd.1 + α u.toProd.1 * v.toProd.2 - α v.toProd.1 * u.toProd.2)
    (fun _ _ _ ↦ by simp [map_add]; ring) (fun _ _ _ ↦ by simp [map_smul]; ring)
    (fun _ _ _ ↦ by simp [map_add]; ring) (fun _ _ _ ↦ by simp [map_smul]; ring)
@[simp, grind =] theorem directSumOmega_apply {K J : Type*} [CommRing K]
    [NonUnitalNonAssocCommRing J] [Module K J] (α : Dual K J) (ω : BilinForm K J)
    (u v : CentralExt K J (0 : BilinForm K J) ⟨fun _ _ ↦ rfl⟩) : directSumOmega α ω u v =
      ω u.toProd.1 v.toProd.1 + α u.toProd.1 * v.toProd.2 - α v.toProd.1 * u.toProd.2 := by rfl
/-- **Prop. 3.3**: `(J, α, ω)` cosymplectic iff `(J ⊕ ⟨e⟩, Ω)` symplectic. -/
theorem isCosymplectic_iff_isSymplectic_centralExtZero {K J : Type*} [Field K]
    [NonUnitalNonAssocCommRing J] [Module K J] (α : Dual K J) (ω : BilinForm K J) :
    IsCosymplectic α ω ↔ IsSymplectic (directSumOmega α ω) := by
  refine ⟨fun h ↦ ?_, fun hΩ ↦ ?_⟩
  · have halt : (directSumOmega α ω).IsAlt := fun u ↦ by simp [h.isAlt u.toProd.1]
    refine ⟨halt, nondegenerate_of_isAlt_separatingLeft halt fun u hu ↦ (by
      have hαx : α u.toProd.1 = 0 := by simpa using hu CentralExt.eVec
      have hx0 : u.toProd.1 = 0 := congrArg Subtype.val <| h.restrict_nondegenerate.1
        ⟨u.toProd.1, hαx⟩ fun y ↦ by
          simpa [hαx, LinearMap.mem_ker.mp y.2] using hu (CentralExt.inl y.1)
      obtain ⟨z, hz⟩ := exists_apply_ne_zero h.alpha_ne_zero
      have hzu : u.toProd.2 = 0 := by simpa [hx0, hz] using hu (CentralExt.inl z)
      exact CentralExt.ext <| by simpa using Prod.ext hx0 hzu),
      fun u v w ↦ by simpa [h.alpha_mul] using h.omega_cyclic u.toProd.1 v.toProd.1 w.toProd.1⟩
  · have hω : ω.IsAlt := fun x ↦ by simpa using hΩ.isAlt (CentralExt.inl x)
    have hα : α ≠ 0 := fun h0 ↦ by
      have he0 : (CentralExt.eVec : CentralExt K J (0 : BilinForm K J) ⟨fun _ _ ↦ rfl⟩) = 0 :=
        hΩ.nondegenerate.1 CentralExt.eVec fun v ↦ by simp [h0]
      simpa using congrArg (·.toProd.2) he0
    obtain ⟨z₀, hz₀⟩ := exists_apply_ne_zero hα
    let z := (α z₀)⁻¹ • z₀; have hz : α z = 1 := by simp [z, inv_mul_cancel₀ hz₀]
    refine ⟨⟨hω, hα, nondegenerate_of_isAlt_separatingLeft (fun x ↦ hω x.1) fun x hx ↦
      Subtype.ext <| by
        let u := CentralExt.ofProd K J (0 : BilinForm K J) ⟨fun _ _ ↦ rfl⟩ (x.1, ω x.1 z)
        have hu0 : u = 0 := hΩ.nondegenerate.1 u fun v ↦ by
          have hxy : ω x.1 (v.toProd.1 - α v.toProd.1 • z) = 0 :=
            hx ⟨v.toProd.1 - α v.toProd.1 • z, by simp [hz]⟩
          simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hxy
          simp [u, LinearMap.mem_ker.mp x.2, hxy]
        simpa [u] using congrArg (·.toProd.1) hu0⟩,
      fun x y ↦ by simpa using hΩ.cyclic_mul (CentralExt.inl x) (CentralExt.inl y) CentralExt.eVec,
      fun x y z ↦ by
        simpa using hΩ.cyclic_mul (CentralExt.inl x) (CentralExt.inl y) (CentralExt.inl z)⟩
end Papers.arxiv_2405_15785
