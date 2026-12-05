module
/- Source paper attribution (adapted work):
   Compatibility definitions (`IsSemilocalRing` and `SkewPowerSeries`) for
   `Papers.arxiv_2407_10232`, preserving all public theorem signatures against
   `PaperLib` `0640ed5a9936`.
-/

public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Data.Finset.MulAntidiagonal
public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.Jacobson.Semiprimary
public import Mathlib.RingTheory.SimpleModule.Basic

import Mathlib.RingTheory.HopkinsLevitzki

/-!
# Local Compatibility Definitions for Semilocal Rings and Skew Power Series

Provides `IsSemilocalRing` (Lam's characterization `IsSemisimpleRing (R ⧸ Ring.jacobson R)`) and
the Hahn-style skew power series ring `SkewPowerSeries R G ω` used in `SemilocalMatrix.lean` and
`SkewExtensions.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2407_10232

/-! ### Semilocal Rings -/

section SemilocalRing

/-- A ring `R` is *semilocal* if `R ⧸ Ring.jacobson R` is semisimple Artinian. -/
class IsSemilocalRing (R : Type*) [Ring R] : Prop where
  isSemisimpleRing_quotient_jacobson : IsSemisimpleRing (R ⧸ Ring.jacobson R)

attribute [instance] IsSemilocalRing.isSemisimpleRing_quotient_jacobson

instance (priority := 100) instIsSemilocalRingOfIsSemisimpleRing {R : Type*} [Ring R]
    [IsSemisimpleRing R] : IsSemilocalRing R :=
  ⟨RingHom.isSemisimpleRing_of_surjective (Ideal.Quotient.mk (Ring.jacobson R))
    Ideal.Quotient.mk_surjective⟩

instance (priority := 100) instIsSemilocalRingOfIsArtinianRing {R : Type*} [Ring R]
    [IsArtinianRing R] : IsSemilocalRing R :=
  ⟨IsSemiprimaryRing.isSemisimpleRing⟩

end SemilocalRing

/-! ### Skew Power Series Rings -/

section SkewPowerSeries

open scoped Pointwise

/-- A skew power series (Malcev–Neumann / Hahn series) over a ring `R` indexed by a partially
ordered cancellative commutative monoid `G` with twisting homomorphism `ω : G →* (R →+* R)`. -/
structure SkewPowerSeries (R : Type*) (G : Type*) [Ring R] [CommMonoid G] [PartialOrder G]
    [IsOrderedCancelMonoid G] (_ω : G →* (R →+* R)) where
  /-- Coefficient function `G → R`. -/
  coeff : G → R
  /-- The support of `coeff` is partially well-ordered. -/
  isPWO_support' : (Function.support coeff).IsPWO

namespace SkewPowerSeries

variable {R G : Type*} [Ring R] [CommMonoid G] [PartialOrder G] [IsOrderedCancelMonoid G]
  {ω : G →* (R →+* R)}

/-- The support of a skew power series is partially well-ordered. -/
lemma isPWO_support (f : SkewPowerSeries R G ω) : (Function.support f.coeff).IsPWO :=
  f.isPWO_support'

@[ext]
theorem ext {f g : SkewPowerSeries R G ω} (h : ∀ s, f.coeff s = g.coeff s) : f = g := by
  cases f; cases g; congr; exact funext h

instance : Zero (SkewPowerSeries R G ω) where
  zero := ⟨0, by simp [Set.isPWO_empty]⟩

@[simp]
lemma coeff_zero (s : G) : (0 : SkewPowerSeries R G ω).coeff s = 0 := rfl

instance : Add (SkewPowerSeries R G ω) where
  add f g := ⟨f.coeff + g.coeff, (f.isPWO_support.union g.isPWO_support).mono
    (Function.support_add f.coeff g.coeff)⟩

@[simp]
lemma coeff_add (f g : SkewPowerSeries R G ω) (s : G) :
    (f + g).coeff s = f.coeff s + g.coeff s := rfl

instance : Neg (SkewPowerSeries R G ω) where
  neg f := ⟨-f.coeff, by simpa [Function.support_neg] using f.isPWO_support⟩

@[simp]
lemma coeff_neg (f : SkewPowerSeries R G ω) (s : G) : (-f).coeff s = -f.coeff s := rfl

instance : Sub (SkewPowerSeries R G ω) where
  sub f g := ⟨f.coeff - g.coeff, (f.isPWO_support.union g.isPWO_support).mono
    (Function.support_sub f.coeff g.coeff)⟩

@[simp]
lemma coeff_sub (f g : SkewPowerSeries R G ω) (s : G) :
    (f - g).coeff s = f.coeff s - g.coeff s := rfl

instance : AddCommGroup (SkewPowerSeries R G ω) where
  add_assoc _ _ _ := by ext; simp [add_assoc]
  zero_add _ := by ext; simp
  add_zero _ := by ext; simp
  add_comm _ _ := by ext; simp [add_comm]
  neg_add_cancel _ := by ext; simp
  sub_eq_add_neg _ _ := by ext; simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Monomial skew power series supported at `g` with coefficient `r`. -/
noncomputable def single (g : G) (r : R) : SkewPowerSeries R G ω :=
  letI := Classical.decEq G
  ⟨fun t ↦ if t = g then r else 0,
    (Set.isPWO_singleton g).mono fun t ht ↦ by
      simp only [Function.mem_support, ne_eq] at ht
      by_contra hne
      exact ht (ite_eq_right hne)⟩

@[simp]
lemma coeff_single_same (g : G) (r : R) :
    (single (ω := ω) g r).coeff g = r := by
  classical
  simp [single]

lemma coeff_single_of_ne {g t : G} (h : t ≠ g) (r : R) :
    (single (ω := ω) g r).coeff t = 0 := by
  classical
  simp [single, h]

lemma support_single_subset (g : G) (r : R) :
    Function.support (single (ω := ω) g r).coeff ⊆ {g} := fun t ht ↦ by
  classical
  simp only [Function.mem_support, ne_eq, Set.mem_singleton_iff] at ht ⊢
  by_contra hne
  exact ht (by simp [single, hne])

/-- The multiplication antidiagonal of two skew power series at `s : G`. -/
noncomputable def mulAntidiagonal (f g : SkewPowerSeries R G ω) (s : G) : Finset (G × G) :=
  Finset.mulAntidiagonal f.isPWO_support g.isPWO_support s

lemma mem_mulAntidiagonal {f g : SkewPowerSeries R G ω} {s : G} {uv : G × G} :
    uv ∈ f.mulAntidiagonal g s ↔ f.coeff uv.1 ≠ 0 ∧ g.coeff uv.2 ≠ 0 ∧ uv.1 * uv.2 = s := by
  simp [mulAntidiagonal, Finset.mem_mulAntidiagonal, Function.mem_support]

noncomputable instance : One (SkewPowerSeries R G ω) where
  one := single 1 1

@[simp]
lemma coeff_one_same : (1 : SkewPowerSeries R G ω).coeff 1 = 1 :=
  coeff_single_same 1 1

lemma coeff_one_of_ne {s : G} (h : s ≠ 1) : (1 : SkewPowerSeries R G ω).coeff s = 0 :=
  coeff_single_of_ne h 1

noncomputable instance : Mul (SkewPowerSeries R G ω) where
  mul f g :=
    ⟨fun s ↦ ∑ uv ∈ f.mulAntidiagonal g s, f.coeff uv.1 * ω uv.1 (g.coeff uv.2),
      (Finset.isPWO_support_mulAntidiagonal (hs := f.isPWO_support)
        (ht := g.isPWO_support)).mono fun s hs ↦ by
        simp only [Function.mem_support, ne_eq, Set.mem_ofPred_eq] at hs ⊢
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        exact hs (by simp [mulAntidiagonal, hemp])⟩

lemma coeff_mul (f g : SkewPowerSeries R G ω) (s : G) :
    (f * g).coeff s = ∑ uv ∈ f.mulAntidiagonal g s, f.coeff uv.1 * ω uv.1 (g.coeff uv.2) := rfl

lemma support_mul_subset {f g : SkewPowerSeries R G ω} :
    Function.support (f * g).coeff ⊆ Function.support f.coeff * Function.support g.coeff :=
  fun s hs ↦ by
    have hne : (Finset.mulAntidiagonal f.isPWO_support g.isPWO_support s).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      exact hs (by simp [coeff_mul, mulAntidiagonal, hemp])
    exact Finset.support_mulAntidiagonal_subset_mul hne

lemma coeff_mul_of_subset {f g : SkewPowerSeries R G ω} {S T : Set G}
    (hS : S.IsPWO) (hT : T.IsPWO)
    (hfS : Function.support f.coeff ⊆ S) (hgT : Function.support g.coeff ⊆ T) (s : G) :
    (f * g).coeff s =
      ∑ uv ∈ Finset.mulAntidiagonal hS hT s, f.coeff uv.1 * ω uv.1 (g.coeff uv.2) := by
  rw [coeff_mul, mulAntidiagonal]
  refine Finset.sum_subset ((Finset.mulAntidiagonal_mono_left hfS).trans
    (Finset.mulAntidiagonal_mono_right hgT)) fun uv huv hnot ↦ ?_
  rw [Finset.mem_mulAntidiagonal] at huv hnot
  by_cases hf0 : f.coeff uv.1 = 0
  · simp [hf0]
  · have hg0 : g.coeff uv.2 = 0 := by
      by_contra hgne
      exact hnot ⟨hf0, hgne, huv.2.2⟩
    simp [hg0]

noncomputable instance : Ring (SkewPowerSeries R G ω) where
  mul_assoc f g h := by
    ext s
    rw [coeff_mul_of_subset (f.isPWO_support.mul g.isPWO_support) h.isPWO_support
          support_mul_subset Set.Subset.rfl,
        coeff_mul_of_subset f.isPWO_support (g.isPWO_support.mul h.isPWO_support)
          Set.Subset.rfl support_mul_subset]
    simp only [coeff_mul, mulAntidiagonal, Finset.sum_mul, Finset.mul_sum, map_sum, map_mul,
      Finset.sum_sigma']
    refine Finset.sum_nbij' (fun ⟨⟨_, c⟩, ⟨a, b⟩⟩ ↦ ⟨(a, b * c), (b, c)⟩)
      (fun ⟨⟨a, _⟩, ⟨b, c⟩⟩ ↦ ⟨(a * b, c), (a, b)⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨⟨ab, c⟩, ⟨a, b⟩⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_mulAntidiagonal] at hx ⊢
      rcases hx with ⟨⟨_, hc, habc⟩, ⟨ha, hb, hab⟩⟩
      exact ⟨⟨ha, Set.mul_mem_mul hb hc, by rw [← mul_assoc, hab, habc]⟩, ⟨hb, hc, trivial⟩⟩
    · rintro ⟨⟨a, bc⟩, ⟨b, c⟩⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_mulAntidiagonal] at hx ⊢
      rcases hx with ⟨⟨ha, _, habc⟩, ⟨hb, hc, hbc⟩⟩
      exact ⟨⟨Set.mul_mem_mul ha hb, hc, by rw [mul_assoc, hbc, habc]⟩, ⟨ha, hb, trivial⟩⟩
    · rintro ⟨⟨ab, c⟩, ⟨a, b⟩⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_mulAntidiagonal] at hx
      ext <;> simp [hx.2.2.2]
    · rintro ⟨⟨a, bc⟩, ⟨b, c⟩⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_mulAntidiagonal] at hx
      ext <;> simp [hx.2.2.2]
    · rintro ⟨⟨ab, c⟩, ⟨a, b⟩⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_mulAntidiagonal] at hx
      rw [← hx.2.2.2, map_mul, mul_assoc]
      rfl
  one_mul f := by
    ext s
    change (single (ω := ω) 1 1 * f).coeff s = f.coeff s
    rw [coeff_mul_of_subset (Set.isPWO_singleton 1) f.isPWO_support
      (support_single_subset 1 1) Set.Subset.rfl]
    by_cases hfs : f.coeff s = 0
    · rw [hfs]
      refine Finset.sum_eq_zero fun ⟨u, v⟩ huv ↦ ?_
      rw [Finset.mem_mulAntidiagonal, Set.mem_singleton_iff] at huv
      rcases huv with ⟨rfl, hfs', h1s⟩
      rw [one_mul] at h1s
      exact absurd hfs (h1s ▸ hfs')
    · rw [Finset.sum_eq_single (1, s)]
      · simp
      · rintro ⟨u, v⟩ huv hne
        rw [Finset.mem_mulAntidiagonal, Set.mem_singleton_iff] at huv
        rcases huv with ⟨rfl, _, h1s⟩
        rw [one_mul] at h1s
        exact (hne (Prod.ext rfl h1s)).elim
      · intro hnot
        rw [Finset.mem_mulAntidiagonal, Set.mem_singleton_iff] at hnot
        exact absurd ⟨rfl, hfs, one_mul s⟩ hnot
  mul_one f := by
    ext s
    change (f * single (ω := ω) 1 1).coeff s = f.coeff s
    rw [coeff_mul_of_subset f.isPWO_support (Set.isPWO_singleton 1)
      Set.Subset.rfl (support_single_subset 1 1)]
    by_cases hfs : f.coeff s = 0
    · rw [hfs]
      refine Finset.sum_eq_zero fun ⟨u, v⟩ huv ↦ ?_
      rw [Finset.mem_mulAntidiagonal, Set.mem_singleton_iff] at huv
      rcases huv with ⟨hfs', rfl, hs1⟩
      rw [mul_one] at hs1
      exact absurd hfs (hs1 ▸ hfs')
    · rw [Finset.sum_eq_single (s, 1)]
      · simp
      · rintro ⟨u, v⟩ huv hne
        rw [Finset.mem_mulAntidiagonal, Set.mem_singleton_iff] at huv
        rcases huv with ⟨_, rfl, hs1⟩
        rw [mul_one] at hs1
        exact (hne (Prod.ext hs1 rfl)).elim
      · intro hnot
        rw [Finset.mem_mulAntidiagonal, Set.mem_singleton_iff] at hnot
        exact absurd ⟨hfs, rfl, mul_one s⟩ hnot
  left_distrib f g h := by
    ext s
    have hU := g.isPWO_support.union h.isPWO_support
    rw [coeff_mul_of_subset f.isPWO_support hU Set.Subset.rfl
          (Function.support_add g.coeff h.coeff),
        coeff_add,
        coeff_mul_of_subset f.isPWO_support hU Set.Subset.rfl Set.subset_union_left,
        coeff_mul_of_subset f.isPWO_support hU Set.Subset.rfl Set.subset_union_right,
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun uv _ ↦ ?_
    simp [map_add, mul_add]
  right_distrib f g h := by
    ext s
    have hU := f.isPWO_support.union g.isPWO_support
    rw [coeff_mul_of_subset hU h.isPWO_support
          (Function.support_add f.coeff g.coeff) Set.Subset.rfl,
        coeff_add,
        coeff_mul_of_subset hU h.isPWO_support Set.subset_union_left Set.Subset.rfl,
        coeff_mul_of_subset hU h.isPWO_support Set.subset_union_right Set.Subset.rfl,
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun uv _ ↦ ?_
    simp [add_mul]
  zero_mul f := by
    ext s
    simp [coeff_mul, mulAntidiagonal]
  mul_zero f := by
    ext s
    simp [coeff_mul, mulAntidiagonal]

/-- Canonical monoid homomorphism `G →* SkewPowerSeries R G ω` sending `g ↦ single g 1`. -/
noncomputable def monomialOne : G →* SkewPowerSeries R G ω where
  toFun g := single g 1
  map_one' := rfl
  map_mul' g h := by
    ext s
    rw [coeff_mul_of_subset (Set.isPWO_singleton g) (Set.isPWO_singleton h)
      (support_single_subset g 1) (support_single_subset h 1)]
    by_cases hs : s = g * h
    · subst hs
      rw [coeff_single_same, Finset.sum_eq_single (g, h)]
      · simp
      · intro uv huv hne
        rw [Finset.mem_mulAntidiagonal, Set.mem_singleton_iff, Set.mem_singleton_iff] at huv
        exact absurd (Prod.ext huv.1 huv.2.1) hne
      · intro hnot
        rw [Finset.mem_mulAntidiagonal, Set.mem_singleton_iff, Set.mem_singleton_iff] at hnot
        exact absurd ⟨rfl, rfl, rfl⟩ hnot
    · rw [coeff_single_of_ne hs 1]
      symm
      refine Finset.sum_eq_zero fun uv huv ↦ ?_
      rw [Finset.mem_mulAntidiagonal, Set.mem_singleton_iff, Set.mem_singleton_iff] at huv
      exact absurd (huv.2.2.symm.trans (by rw [huv.1, huv.2.1])) hs

lemma coeff_monomialOne_of_ne {g s : G} (h : s ≠ g) :
    (monomialOne (ω := ω) g).coeff s = 0 :=
  coeff_single_of_ne h 1

end SkewPowerSeries

end SkewPowerSeries

end Papers.arxiv_2407_10232
