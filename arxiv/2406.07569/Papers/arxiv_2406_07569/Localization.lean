module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. V. Bavula, "$\D$-locally nilpotent
   algebras, their ideal structure and simplicity criteria", arXiv:2406.07569,
   https://arxiv.org/abs/2406.07569. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.OreLocalization.DenominatorSet
public import Mathlib.Algebra.Algebra.Subalgebra.Operations
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.RingTheory.SimpleRing.Basic
public import TauCeti.Algebra.Lie.Derivation.Basic
public import TauCeti.LinearAlgebra.End.LocallyNilpotent
public import TauCeti.RingTheory.Derivation.LocallyNilpotent
public import TauCeti.RingTheory.TwoSidedIdeal.Quotient

import Mathlib.Data.Set.Finite.Lattice

/-!
# Ore Localizations of $\Delta$-Locally Nilpotent Algebras and $\mathrm{ad}$-Nilpotent Monoids

This module formalizes the Ore localization theory of V. V. Bavula (arXiv:2406.07569v1, Section 2)
under standard Lean axioms:
1. Commutator binomial expansions for $s^m r$ and $r s^m$, plus $s^n r = \mathrm{ad}_s^n(r)$
   ($r s = 0$) and $r s^n = (-\mathrm{ad}_s)^n(r)$ ($s r = 0$).
2. Two-sided denominator sets $S = \langle G \rangle$ from $\mathrm{ad}$-locally nilpotent
   generators, $S^{-1} R \simeq+* (R^{\mathrm{op}}[S^{\mathrm{op}\,-1}])^{\mathrm{op}}$, localized
   ideals $S^{-1} I = I S^{-1}$, the $S$-saturated ideal order isomorphism, and simplicity.
3. Localization and quotient descent of $\Delta \subseteq \mathrm{Der}_A(E)$ for
   $S \in \mathrm{Den}_l(E, I)$ with $S \subseteq N_\Delta(E)_0$, and the $K$-algebra and
   filtration isomorphisms for $S^{-1} N_\Delta(E)$ and $N_\Delta(S^{-1} E)$.

## Main declarations

- `Papers.«arxiv-2406.07569».adLeft`, `Papers.«arxiv-2406.07569».pow_mul_eq_sum_adLeft`,
  `Papers.«arxiv-2406.07569».mul_pow_eq_sum_neg_adLeft`,
  `Papers.«arxiv-2406.07569».pow_mul_eq_adLeft_pow_of_mul_eq_zero`,
  `Papers.«arxiv-2406.07569».mul_pow_eq_neg_adLeft_pow_of_mul_eq_zero`,
  `Papers.«arxiv-2406.07569».isDenominatorSet_of_closure_adLeft_nilpotent`,
  `Papers.«arxiv-2406.07569».leftRightOreRingEquiv`, `Papers.«arxiv-2406.07569».locTwoSidedIdeal`,
  `Papers.«arxiv-2406.07569».mem_locTwoSidedIdeal_iff_rightFrac`,
  `Papers.«arxiv-2406.07569».IsSSaturated`, `Papers.«arxiv-2406.07569».sSaturatedIdealOrderIso`,
  `Papers.«arxiv-2406.07569».isSimpleRing_oreLocalization`,
  `Papers.«arxiv-2406.07569».IsSubalgebraDerivation`,
  `Papers.«arxiv-2406.07569».deltaNilpotentComp`,
  `Papers.«arxiv-2406.07569».deltaNilpotentSubalgebra`, `Papers.«arxiv-2406.07569».locDerivation`,
  `Papers.«arxiv-2406.07569».locDelta`, `Papers.«arxiv-2406.07569».locDeltaNilpotentAlgEquivOfBot`,
  `Papers.«arxiv-2406.07569».locDeltaNilpotentCompLinearEquivOfBot`,
  `Papers.«arxiv-2406.07569».locDeltaNilpotentAlgEquivOfFinite`,
  `Papers.«arxiv-2406.07569».locDeltaNilpotentCompLinearEquivOfFinite`,
  `Papers.«arxiv-2406.07569».quotOreLocalizationAlgEquiv`,
  `Papers.«arxiv-2406.07569».quotLocDeltaNilpotentAlgEquiv`,
  `Papers.«arxiv-2406.07569».quotDeltaNilpotentAlgEquivLoc`.

## Source correspondence

- V. V. Bavula, arXiv:2406.07569v1, Section 2 (`main.tex` lines 1529–1624): `\label{smr=mi}`,
  `\label{smr=mi1}`, `\label{snr=ads}`, `\label{C2Jan20}`, `\label{A2Jan20}`, `\label{B2Jan20}`.

## Formalization notes

None.
-/

public section

open scoped OreLocalization

namespace Papers.arxiv_2406_07569

/-! ### 1. Adjoint-power and commutator binomial identities -/

section AdjointBinomial
variable {R : Type*} [Ring R]
/-- Left inner derivation $\mathrm{ad}_s : R \to_{\mathbb{Z}} R$, $r \mapsto s r - r s$. -/
def adLeft (s : R) : Module.End ℤ R where
  toFun r := s * r - r * s
  map_add' x y := by rw [mul_add, add_mul, add_sub_add_comm]
  map_smul' n x := by
    simp only [RingHom.id_apply, zsmul_eq_mul, mul_sub]
    rw [← mul_assoc s, ← (Int.cast_commute n s).eq, mul_assoc, mul_assoc]
@[simp, grind =] lemma adLeft_apply (s r : R) : adLeft s r = s * r - r * s := (rfl)
@[grind =] lemma neg_adLeft_apply (s r : R) : (-adLeft s : Module.End ℤ R) r = r * s - s * r
    := by simp [adLeft_apply]
private lemma adLeft_op_pow (s r : R) (n : ℕ) : (adLeft (MulOpposite.op s) ^ n) (MulOpposite.op r)
    = MulOpposite.op (((-adLeft s) ^ n) r) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ' (adLeft _), mul_apply_eq_comp, ih, adLeft_apply, pow_succ' (-adLeft s),
      mul_apply_eq_comp, neg_adLeft_apply, ← MulOpposite.op_mul, ← MulOpposite.op_mul, ←
      MulOpposite.op_sub]
private lemma sum_choose_succ_nsmul {M : Type*} [AddCommMonoid M] (m : ℕ) (F : ℕ → M) : (∑ i ∈
    Finset.range (m + 1), m.choose i • F (i + 1)) + (∑ i ∈ Finset.range (m + 1), m.choose i • F i)
    = ∑ i ∈ Finset.range (m + 2), (m + 1).choose i • F i := by
  rw [Finset.sum_range_succ' (fun i ↦ (m + 1).choose i • F i) (m + 1)]
  simp only [Nat.choose_zero_right, one_nsmul, Nat.choose_succ_succ, add_nsmul,
    Finset.sum_add_distrib]
  rw [add_assoc]; congr 1
  rw [Finset.sum_range_succ' (fun i ↦ m.choose i • F i) m, Finset.sum_range_succ (fun i ↦ m.choose
    (i + 1) • F (i + 1)) m]
  simp [Nat.choose_zero_right]
/-- Left commutator binomial expansion:
$s^m r = \sum_{i=0}^m \binom{m}{i} \mathrm{ad}_s^i(r) s^{m-i}$. -/
theorem pow_mul_eq_sum_adLeft (s r : R) (m : ℕ) : s ^ m * r = ∑ i ∈ Finset.range (m + 1), m.choose
    i • ((adLeft s ^ i) r * s ^ (m - i)) := by
  induction m generalizing r with
  | zero => simp
  | succ m ih =>
    have hsr : s * r = adLeft s r + r * s := by simp [sub_add_cancel]
    rw [pow_succ, mul_assoc, hsr, mul_add, ← mul_assoc, ih (adLeft s r), ih r, Finset.sum_mul, ←
      sum_choose_succ_nsmul m (fun i ↦ (adLeft s ^ i) r * s ^ (m + 1 - i))]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) (Finset.sum_congr rfl fun i hi ↦
      ?_)
    · rw [pow_succ (adLeft s), mul_apply_eq_comp, Nat.succ_sub_succ_eq_sub]
    · have hsub : m - i + 1 = m + 1 - i := by have := Finset.mem_range.mp hi; omega
      rw [smul_mul_assoc, mul_assoc, ← pow_succ, hsub]
/-- Right commutator binomial expansion:
$r s^m = \sum_{i=0}^m \binom{m}{i} s^{m-i} (-\mathrm{ad}_s)^i(r)$. -/
theorem mul_pow_eq_sum_neg_adLeft (s r : R) (m : ℕ) : r * s ^ m = ∑ i ∈ Finset.range (m + 1),
    m.choose i • (s ^ (m - i) * ((-adLeft s) ^ i) r) := by
  induction m generalizing r with
  | zero => simp
  | succ m ih =>
    have hrs : r * s = (-adLeft s : Module.End ℤ R) r + s * r := by simp [sub_add_cancel]
    rw [pow_succ', ← mul_assoc, hrs, add_mul, mul_assoc, ih ((-adLeft s : Module.End ℤ R) r), ih r,
      Finset.mul_sum, ← sum_choose_succ_nsmul m (fun i ↦ s ^ (m + 1 - i) * ((-adLeft s) ^ i) r)]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) (Finset.sum_congr rfl fun i hi ↦
      ?_)
    · rw [pow_succ (-adLeft s), mul_apply_eq_comp, Nat.succ_sub_succ_eq_sub]
    · have hsub : m - i + 1 = m + 1 - i := by have := Finset.mem_range.mp hi; omega
      rw [mul_smul_comm, ← mul_assoc, ← pow_succ', hsub]
/-- Left adjoint power annihilation: if $r s = 0$, then $s^n r = \mathrm{ad}_s^n(r)$. -/
theorem pow_mul_eq_adLeft_pow_of_mul_eq_zero {s r : R} (hrs : r * s = 0) (n : ℕ) : s ^ n * r =
    (adLeft s ^ n) r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' (adLeft s), mul_apply_eq_comp, ← ih, adLeft_apply, ← mul_assoc, ← pow_succ' s,
      mul_assoc, hrs, mul_zero, sub_zero]
/-- Right adjoint power annihilation: if $s r = 0$, then $r s^n = (-\mathrm{ad}_s)^n(r)$. -/
theorem mul_pow_eq_neg_adLeft_pow_of_mul_eq_zero {s r : R} (hsr : s * r = 0) (n : ℕ) : r * s ^ n =
    ((-adLeft s) ^ n) r := by
  have hop : MulOpposite.op r * MulOpposite.op s = 0 := by rw [← MulOpposite.op_mul, hsr]; rfl
  have h := congr_arg MulOpposite.unop (pow_mul_eq_adLeft_pow_of_mul_eq_zero hop n)
  rwa [adLeft_op_pow, ← MulOpposite.op_pow, ← MulOpposite.op_mul, MulOpposite.unop_op,
    MulOpposite.unop_op] at h
private lemma neg_adLeft_pow_mem_twoSidedIdeal {I : TwoSidedIdeal R} (s : R) (k : ℕ) {x : R} (hx :
    x ∈ I) : ((-adLeft s) ^ k) x ∈ I := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ' (-adLeft s), mul_apply_eq_comp, neg_adLeft_apply]
    exact I.sub_mem (I.mul_mem_right _ s ih) (I.mul_mem_left s _ ih)
end AdjointBinomial

/-! ### 2. Denominator sets generated by $\mathrm{ad}$-locally nilpotent elements -/

section AdNilpotentDenominatorSet
variable {R : Type*} [Ring R]
private lemma exists_adLeft_pow_succ_eq_zero {g : R} (hg : ∀ r : R, ∃ n : ℕ, (adLeft g ^ n) r = 0)
    (r : R) : ∃ n : ℕ, (adLeft g ^ (n + 1)) r = 0 := by
  obtain ⟨n, hn⟩ := hg r; cases n with
  | zero => simp only [pow_zero, one_apply_eq_self] at hn; exact ⟨0, by simp [hn]⟩
  | succ n => exact ⟨n, hn⟩
private lemma op_eq_closure_op_image {S : Submonoid R} {G : Set R} (hSG : S = Submonoid.closure G)
    : S.op = Submonoid.closure (MulOpposite.op '' G) := by
  refine le_antisymm (fun x hx ↦ ?_) (Submonoid.closure_le.mpr ?_)
  · suffices ∀ y ∈ Submonoid.closure G,
        MulOpposite.op y ∈ Submonoid.closure (MulOpposite.op '' G) by
      simpa using this x.unop (hSG ▸ hx)
    intro y hy; induction hy using Submonoid.closure_induction with
    | mem g hg => exact Submonoid.subset_closure ⟨g, hg, rfl⟩
    | one => exact Submonoid.one_mem _
    | mul a b _ _ iha ihb => rw [MulOpposite.op_mul]; exact Submonoid.mul_mem _ ihb iha
  · rintro _ ⟨g, hg, rfl⟩; exact hSG ▸ Submonoid.subset_closure hg
private lemma op_image_adLeft_nilpotent {G : Set R} (had : ∀ g ∈ G, ∀ r : R, ∃ n : ℕ, (adLeft g ^
    n) r = 0) : ∀ g' ∈ MulOpposite.op '' G, ∀ r' : Rᵐᵒᵖ, ∃ n : ℕ, (adLeft g' ^ n) r' = 0 := by
  rintro _ ⟨g, hg, rfl⟩ r'; obtain ⟨n, hn⟩ := had g hg r'.unop; refine ⟨n, ?_⟩
  rw [← MulOpposite.op_unop r', adLeft_op_pow, (Module.End.neg_pow_apply_eq_zero_iff (adLeft g) n
    r'.unop).mpr hn, MulOpposite.op_zero]
/-- Left Ore condition for $S = \langle G \rangle$ generated by $\mathrm{ad}$-locally nilpotent
elements. -/
theorem satisfiesLeftOre_of_closure_adLeft_nilpotent {S : Submonoid R} {G : Set R} (hSG : S =
    Submonoid.closure G) (had : ∀ g ∈ G, ∀ r : R, ∃ n : ℕ, (adLeft g ^ n) r = 0) :
    OreLocalization.SatisfiesLeftOre S := by
  rw [OreLocalization.satisfiesLeftOre_iff]; rintro a ⟨x, hx⟩
  suffices ∀ z ∈ Submonoid.closure G, ∀ a : R, ∃ (a' : R) (s' : S), (s' : R) * a = a' * z from
    this x (hSG ▸ hx) a
  intro z hz; induction hz using Submonoid.closure_induction with
  | mem g hg =>
    intro a; obtain ⟨n, hn⟩ := exists_adLeft_pow_succ_eq_zero (had g hg) a
    refine ⟨∑ i ∈ Finset.range (n + 1), (n + 1).choose i • ((adLeft g ^ i) a * g ^ (n - i)), ⟨g ^
      (n + 1), S.pow_mem (hSG ▸ Submonoid.subset_closure hg) (n + 1)⟩, ?_⟩
    rw [pow_mul_eq_sum_adLeft g a (n + 1), Finset.sum_range_succ, hn, zero_mul, smul_zero,
      add_zero, Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hsub : n + 1 - i = n - i + 1 := by have := Finset.mem_range.mp hi; omega
    rw [smul_mul_assoc, mul_assoc, ← pow_succ, hsub]
  | one => intro a; exact ⟨a, 1, by simp⟩
  | mul x y _ _ ihx ihy =>
    intro a; obtain ⟨r₁, s₁, h₁⟩ := ihy a; obtain ⟨r₂, s₂, h₂⟩ := ihx r₁
    exact ⟨r₂, s₂ * s₁, by rw [Submonoid.coe_mul, mul_assoc, h₁, ← mul_assoc, h₂, mul_assoc]⟩
/-- Right Ore condition for $S = \langle G \rangle$ generated by $\mathrm{ad}$-locally nilpotent
elements. -/
theorem satisfiesRightOre_of_closure_adLeft_nilpotent {S : Submonoid R} {G : Set R} (hSG : S =
    Submonoid.closure G) (had : ∀ g ∈ G, ∀ r : R, ∃ n : ℕ, (adLeft g ^ n) r = 0) :
    OreLocalization.SatisfiesRightOre S :=
  OreLocalization.satisfiesRightOre_iff_satisfiesLeftOre_op.mpr
    (satisfiesLeftOre_of_closure_adLeft_nilpotent (op_eq_closure_op_image hSG)
      (op_image_adLeft_nilpotent had))
/-- Left reversibility (`rightTorsionSet S ⊆ leftTorsionSet S`) for $S = \langle G \rangle$. -/
theorem rightTorsionSet_subset_of_closure_adLeft_nilpotent {S : Submonoid R} {G : Set R} (hSG : S =
    Submonoid.closure G) (had : ∀ g ∈ G, ∀ r : R, ∃ n : ℕ, (adLeft g ^ n) r = 0) :
    OreLocalization.rightTorsionSet S ⊆ OreLocalization.leftTorsionSet S := by
  rintro r ⟨⟨x, hx⟩, hrs⟩
  suffices ∀ z ∈ Submonoid.closure G, ∀ r : R, r * z = 0 → r ∈ OreLocalization.leftTorsionSet S from
    this x (hSG ▸ hx) r hrs
  intro z hz; induction hz using Submonoid.closure_induction with
  | mem g hg =>
    intro r hrs; obtain ⟨n, hn⟩ := had g hg r
    exact ⟨⟨g ^ n, S.pow_mem (hSG ▸ Submonoid.subset_closure hg) n⟩, by rw
      [pow_mul_eq_adLeft_pow_of_mul_eq_zero hrs n, hn]⟩
  | one => intro r hrs; exact ⟨1, by simpa using hrs⟩
  | mul x y _ _ ihx ihy =>
    intro r hrs; obtain ⟨s₁, hs₁⟩ := ihy (r * x) (by rwa [mul_assoc])
    obtain ⟨s₂, hs₂⟩ := ihx ((s₁ : R) * r) (by rwa [mul_assoc])
    exact ⟨s₂ * s₁, by rw [Submonoid.coe_mul, mul_assoc, hs₂]⟩
/-- Right reversibility (`leftTorsionSet S ⊆ rightTorsionSet S`) for $S = \langle G \rangle$. -/
theorem leftTorsionSet_subset_of_closure_adLeft_nilpotent {S : Submonoid R} {G : Set R} (hSG : S =
    Submonoid.closure G) (had : ∀ g ∈ G, ∀ r : R, ∃ n : ℕ, (adLeft g ^ n) r = 0) :
    OreLocalization.leftTorsionSet S ⊆ OreLocalization.rightTorsionSet S := fun _ hr ↦
  OreLocalization.mem_leftTorsionSet_op_iff.mp
    (rightTorsionSet_subset_of_closure_adLeft_nilpotent (op_eq_closure_op_image hSG)
      (op_image_adLeft_nilpotent had) (OreLocalization.mem_rightTorsionSet_op_iff.mpr hr))
/-- Any multiplicative set $S = \langle G \rangle$ ($0 \notin S$) generated by $\mathrm{ad}$-locally
nilpotent elements is a two-sided denominator set. -/
theorem isDenominatorSet_of_closure_adLeft_nilpotent {S : Submonoid R} (hS0 :
    OreLocalization.IsMultiplicativeSet S) {G : Set R} (hSG : S = Submonoid.closure G) (had : ∀ g ∈
    G, ∀ r : R, ∃ n : ℕ, (adLeft g ^ n) r = 0) : OreLocalization.IsDenominatorSet S :=
  ⟨⟨hS0, satisfiesLeftOre_of_closure_adLeft_nilpotent hSG had,
      rightTorsionSet_subset_of_closure_adLeft_nilpotent hSG had⟩,
   ⟨hS0, satisfiesRightOre_of_closure_adLeft_nilpotent hSG had,
      leftTorsionSet_subset_of_closure_adLeft_nilpotent hSG had⟩⟩
/-- Canonical `IsLeftDenominatorSetWith` witness for $S = \langle G \rangle$. -/
theorem isLeftDenominatorSetWith_of_closure_adLeft_nilpotent {S : Submonoid R} (hS0 :
    OreLocalization.IsMultiplicativeSet S) {G : Set R} (hSG : S = Submonoid.closure G) (had : ∀ g ∈
    G, ∀ r : R, ∃ n : ℕ, (adLeft g ^ n) r = 0) : OreLocalization.IsLeftDenominatorSetWith S
    (OreLocalization.leftAssocIdeal (satisfiesLeftOre_of_closure_adLeft_nilpotent hSG had)) :=
  ⟨(isDenominatorSet_of_closure_adLeft_nilpotent hS0 hSG had).1,
    fun _ ↦ OreLocalization.mem_leftAssocIdeal_iff _⟩
private lemma leftFrac_eq_rightFrac_of_rel {S : Submonoid R} [OreLocalization.OreSet S] {i i' : R}
    {s s' : S} (h : i * (s' : R) = (s : R) * i') : (i /ₒ s : R[S⁻¹]) = (i' /ₒ (1 : S)) * ((1 : R)
    /ₒ s') := by
  refine (OreLocalization.numeratorUnit s).isUnit.mul_left_cancel ((OreLocalization.numeratorUnit
    s').isUnit.mul_right_cancel ?_)
  have hinv : (((1 : R) /ₒ s') : R[S⁻¹]) * ((s' : R) /ₒ 1) = 1 := (OreLocalization.numeratorUnit
    s').inv_val
  change ((s : R) /ₒ (1 : S)) * (i /ₒ s) * ((s' : R) /ₒ 1) = ((s : R) /ₒ 1) * ((i' /ₒ 1) * (1 /ₒ
    s')) * ((s' : R) /ₒ 1)
  rw [OreLocalization.mul_cancel, OreLocalization.mul_div_one, h, ← OreLocalization.mul_div_one,
    mul_assoc ((s : R) /ₒ 1), mul_assoc (i' /ₒ (1 : S)), hinv, mul_one]
private def leftOpNumRingHom (S : Submonoid R) [OreLocalization.OreSet S] : Rᵐᵒᵖ →+* (R[S⁻¹])ᵐᵒᵖ :=
  { toFun := fun r ↦ MulOpposite.op (OreLocalization.numeratorRingHom (S := S) r.unop)
    map_one' := MulOpposite.unop_injective OreLocalization.one_def.symm, map_zero' := by simp
    map_mul' := fun x y ↦ by rw [MulOpposite.unop_mul, map_mul, MulOpposite.op_mul]
    map_add' := fun x y ↦ by rw [MulOpposite.unop_add, map_add, MulOpposite.op_add] }
private def leftOpNumeratorUnitsHom (S : Submonoid R) [OreLocalization.OreSet S] : S.op →*
    ((R[S⁻¹])ᵐᵒᵖ)ˣ where
  toFun s := Units.opEquiv.symm
    (MulOpposite.op (OreLocalization.numeratorUnit (S := S) ⟨s.1.unop, s.2⟩))
  map_one' := Units.ext (MulOpposite.unop_injective OreLocalization.one_def.symm)
  map_mul' s₁ s₂ := Units.ext <| by
    change MulOpposite.op (((s₁.1 * s₂.1).unop /ₒ (1 : S) : R[S⁻¹])) = _
    rw [MulOpposite.unop_mul, ← OreLocalization.mul_div_one, MulOpposite.op_mul]; rfl
private noncomputable def rightToLeftOreRingHom (S : Submonoid R) [OreLocalization.OreSet S]
    [OreLocalization.OreSet S.op] : ((Rᵐᵒᵖ)[S.op⁻¹])ᵐᵒᵖ →+* R[S⁻¹] :=
  { toFun := fun q ↦ (OreLocalization.universalHom (leftOpNumRingHom S) (leftOpNumeratorUnitsHom S)
      (fun _ ↦ rfl) q.unop).unop, map_one' := by simp, map_zero' := by simp
    map_mul' := fun x y ↦ by rw [MulOpposite.unop_mul, map_mul, MulOpposite.unop_mul]
    map_add' := fun x y ↦ by rw [MulOpposite.unop_add, map_add, MulOpposite.unop_add] }
private lemma rightToLeftOreRingHom_apply (S : Submonoid R) [OreLocalization.OreSet S]
    [OreLocalization.OreSet S.op] (r : Rᵐᵒᵖ) (s : S.op) : rightToLeftOreRingHom S (MulOpposite.op
    (r /ₒ s)) = ((r.unop /ₒ (1 : S)) : R[S⁻¹]) * ((1 : R) /ₒ ⟨s.1.unop, s.2⟩) :=
  congr_arg MulOpposite.unop (OreLocalization.universalHom_apply (leftOpNumRingHom S)
    (leftOpNumeratorUnitsHom S) (fun _ ↦ rfl) (r := r) (s := s))
/-- Canonical ring isomorphism
$S^{-1} R \simeq+* (R^{\mathrm{op}}[S^{\mathrm{op}\,-1}])^{\mathrm{op}}$ identifying left and right
Ore localizations. -/
noncomputable def leftRightOreRingEquiv (S : Submonoid R) [OreLocalization.OreSet S]
    [OreLocalization.OreSet S.op] : R[S⁻¹] ≃+* ((Rᵐᵒᵖ)[S.op⁻¹])ᵐᵒᵖ :=
  (RingEquiv.ofBijective (rightToLeftOreRingHom S)
    ⟨by
      rw [injective_iff_map_eq_zero]; intro q hq
      obtain ⟨x, rfl⟩ : ∃ x, MulOpposite.op x = q := ⟨q.unop, MulOpposite.op_unop q⟩
      induction x using OreLocalization.ind with | _ r s =>
      rw [rightToLeftOreRingHom_apply] at hq
      have hr0 : (r.unop /ₒ (1 : S) : R[S⁻¹]) = 0 := (OreLocalization.numeratorUnit (⟨s.1.unop,
        s.2⟩ : S))⁻¹.isUnit.mul_right_cancel (hq.trans (zero_mul _).symm)
      obtain ⟨t, ht⟩ := OreLocalization.oreDiv_eq_zero_iff_mem_leftTorsionSet.mp hr0
      have htop : r * MulOpposite.op (t : R) = 0 := by
        rw [← MulOpposite.op_unop r, ← MulOpposite.op_mul, ht, MulOpposite.op_zero]
      obtain ⟨u, hu⟩ := OreLocalization.ore_right_cancel r 0 (⟨MulOpposite.op t.1, t.2⟩ : S.op) (by
        simpa using htop)
      have hu0 : u • r = 0 := by simpa [Submonoid.smul_def] using hu
      rw [OreLocalization.expand' r s u, hu0, OreLocalization.zero_oreDiv, MulOpposite.op_zero],
     fun y ↦ by
      induction y using OreLocalization.ind with | _ r s =>
      let s_op : S.op := ⟨MulOpposite.op s.1, s.2⟩
      let r' := OreLocalization.oreNum (MulOpposite.op r) s_op
      let s' := OreLocalization.oreDenom (MulOpposite.op r) s_op
      have heq := congr_arg MulOpposite.unop (OreLocalization.ore_eq (MulOpposite.op r) s_op)
      simp only [MulOpposite.unop_mul, MulOpposite.unop_op] at heq
      exact ⟨MulOpposite.op (r' /ₒ s'), (rightToLeftOreRingHom_apply S r' s').trans
        (leftFrac_eq_rightFrac_of_rel (s := s) (s' := ⟨s'.1.unop, s'.2⟩) heq).symm⟩⟩).symm
@[simp, grind =] theorem leftRightOreRingEquiv_symm_rightFrac (S : Submonoid R)
    [OreLocalization.OreSet S] [OreLocalization.OreSet S.op] (r : R) (s : S) :
    (leftRightOreRingEquiv S).symm (MulOpposite.op ((MulOpposite.op r) /ₒ (⟨MulOpposite.op s.1,
    s.2⟩ : S.op))) = ((r /ₒ (1 : S)) : R[S⁻¹]) * ((1 : R) /ₒ s) :=
  rightToLeftOreRingHom_apply S (MulOpposite.op r) ⟨MulOpposite.op s.1, s.2⟩
private lemma exists_ideal_mul_comm_right {T : Submonoid R} {G : Set R} (hTG : T =
    Submonoid.closure G) (had : ∀ g ∈ G, ∀ r : R, ∃ n : ℕ, (adLeft g ^ n) r = 0) (I : TwoSidedIdeal
    R) {s i : R} (hs : s ∈ T) (hi : i ∈ I) : ∃ (i' : R) (s' : T), i' ∈ I ∧ i * (s' : R) = s * i' :=
    by
  suffices ∀ s ∈ Submonoid.closure G, ∀ i ∈ I, ∃ (i' : R) (s' : T), i' ∈ I ∧ i * (s' : R) = s * i'
    from this s (hTG ▸ hs) i hi
  intro s hscl; induction hscl using Submonoid.closure_induction with
  | mem g hg =>
    intro i hi; obtain ⟨n, hn⟩ := exists_adLeft_pow_succ_eq_zero (had g hg) i
    have hn' := (Module.End.neg_pow_apply_eq_zero_iff (adLeft g) (n + 1) i).mpr hn
    let i' := ∑ k ∈ Finset.range (n + 1), (n + 1).choose k • (g ^ (n - k) * ((-adLeft g) ^ k) i)
    refine ⟨i', ⟨g ^ (n + 1), T.pow_mem (hTG ▸ Submonoid.subset_closure hg) (n + 1)⟩,
      Finset.sum_induction _ (· ∈ I) (fun _ _ ↦ I.add_mem) I.zero_mem fun k _ ↦ I.nsmul_mem _
      (I.mul_mem_left _ _ (neg_adLeft_pow_mem_twoSidedIdeal g k hi)), ?_⟩
    rw [mul_pow_eq_sum_neg_adLeft g i (n + 1), Finset.sum_range_succ, hn', mul_zero, smul_zero,
      add_zero]; dsimp only [i']; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hsub : n + 1 - k = n - k + 1 := by have := Finset.mem_range.mp hk; omega
    rw [mul_smul_comm, ← mul_assoc, ← pow_succ', hsub]
  | one => intro i hi; exact ⟨i, 1, hi, by simp⟩
  | mul x y _ _ ihx ihy =>
    intro i hi; obtain ⟨i₁, s₁, hi₁, eq₁⟩ := ihx i hi; obtain ⟨i₂, s₂, hi₂, eq₂⟩ := ihy i₁ hi₁
    exact ⟨i₂, s₁ * s₂, hi₂, by rw [Submonoid.coe_mul, ← mul_assoc, eq₁, mul_assoc, eq₂, mul_assoc]⟩
private lemma exists_ideal_mul_comm_left {T : Submonoid R} {G : Set R} (hTG : T = Submonoid.closure
    G) (had : ∀ g ∈ G, ∀ r : R, ∃ n : ℕ, (adLeft g ^ n) r = 0) (I : TwoSidedIdeal R) {s i : R} (hs
    : s ∈ T) (hi : i ∈ I) : ∃ (i' : R) (s' : T), i' ∈ I ∧ i' * s = (s' : R) * i := by
  obtain ⟨i', s', hi', hrel⟩ := exists_ideal_mul_comm_right (op_eq_closure_op_image hTG)
    (op_image_adLeft_nilpotent had) I.op (s := MulOpposite.op s) (i := MulOpposite.op i) hs
    (TwoSidedIdeal.mem_op_iff.mpr hi)
  exact ⟨i'.unop, ⟨s'.1.unop, s'.2⟩, TwoSidedIdeal.mem_op_iff.mp hi', (congr_arg MulOpposite.unop
    hrel).symm⟩
private def locLeftSet (S : Submonoid R) [OreLocalization.OreSet S] (I : TwoSidedIdeal R) : Set
    R[S⁻¹] := {x : R[S⁻¹] | ∃ (i : R) (s : S), i ∈ I ∧ x = i /ₒ s}
private def locRightSet (S : Submonoid R) [OreLocalization.OreSet S] (I : TwoSidedIdeal R) : Set
    R[S⁻¹] := {x : R[S⁻¹] | ∃ (i : R) (s : S), i ∈ I ∧ x = (i /ₒ (1 : S)) * ((1 : R) /ₒ s)}
section LocalizedIdeals
variable {S : Submonoid R} [OreLocalization.OreSet S]
private lemma locLeftSet_subset_locRightSet {G : Set R} (hSG : S = Submonoid.closure G) (had : ∀ g
    ∈ G, ∀ r : R, ∃ n : ℕ, (adLeft g ^ n) r = 0) (I : TwoSidedIdeal R) : locLeftSet S I ⊆
    locRightSet S I := fun _ ⟨i, s, hi, hx⟩ ↦ by
  obtain ⟨i', s', hi', hrel⟩ := exists_ideal_mul_comm_right hSG had I s.2 hi
  exact ⟨i', s', hi', hx.trans (leftFrac_eq_rightFrac_of_rel hrel)⟩
private lemma locRightSet_subset_locLeftSet {G : Set R} (hSG : S = Submonoid.closure G) (had : ∀ g
    ∈ G, ∀ r : R, ∃ n : ℕ, (adLeft g ^ n) r = 0) (I : TwoSidedIdeal R) : locRightSet S I ⊆
    locLeftSet S I := fun _ ⟨i, s, hi, hx⟩ ↦ by
  obtain ⟨i', s', hi', hrel⟩ := exists_ideal_mul_comm_left hSG had I s.2 hi
  exact ⟨i', s', hi', hx.trans (leftFrac_eq_rightFrac_of_rel hrel).symm⟩
/-- Localized two-sided ideal $S^{-1} I = I S^{-1}$ of $R[S^{-1}]$ when $S = \langle G \rangle$. -/
def locTwoSidedIdeal {G : Set R} (hSG : S = Submonoid.closure G) (had : ∀ g ∈ G, ∀ r : R, ∃ n : ℕ,
    (adLeft g ^ n) r = 0) (I : TwoSidedIdeal R) : TwoSidedIdeal R[S⁻¹] :=
  TwoSidedIdeal.mk' (locLeftSet S I) ⟨0, 1, I.zero_mem, by rw [OreLocalization.zero_def]⟩
    (fun ⟨i₁, s₁, hi₁, hx⟩ ⟨i₂, s₂, hi₂, hy⟩ ↦ by
      rw [hx, hy, OreLocalization.oreDiv_add_oreDiv]
      exact ⟨_, _, I.add_mem (I.mul_mem_left _ _ hi₁) (I.mul_mem_left _ _ hi₂), rfl⟩)
    (fun ⟨i, s, hi, hx⟩ ↦ ⟨-i, s, I.neg_mem hi, by rw [hx, OreLocalization.neg_def]⟩)
    (fun {q _} ⟨i, s, hi, hy⟩ ↦ by
      induction q using OreLocalization.ind with | _ r t
      rw [hy, OreLocalization.oreDiv_mul_oreDiv]; exact ⟨_, _, I.mul_mem_left _ _ hi, rfl⟩)
    (fun {_ q} ⟨i, s, hi, hx⟩ ↦ by
      induction q using OreLocalization.ind with | _ r t
      obtain ⟨i', t', hi', heq⟩ := locRightSet_subset_locLeftSet hSG had I ⟨i, t, hi, rfl⟩
      have hcalc : (i /ₒ s : R[S⁻¹]) * (r /ₒ t) = (i' * r) /ₒ (t' * s) := by
        rw [show (i /ₒ s : R[S⁻¹]) = (1 /ₒ s) * (i /ₒ 1) by
            rw [OreLocalization.mul_div_one, one_mul],
          show (r /ₒ t : R[S⁻¹]) = ((1 : R) /ₒ t) * (r /ₒ 1) by
            rw [OreLocalization.mul_div_one, one_mul],
          mul_assoc ((1 : R) /ₒ s), ← mul_assoc (i /ₒ (1 : S)), heq, ← mul_assoc,
          OreLocalization.one_div_mul, OreLocalization.mul_div_one]
      rw [hx, hcalc]; exact ⟨i' * r, t' * s, I.mul_mem_right _ _ hi', rfl⟩)
@[simp, grind =] theorem mem_locTwoSidedIdeal_iff {G : Set R} (hSG : S = Submonoid.closure G) (had
    : ∀ g ∈ G, ∀ r : R, ∃ n : ℕ, (adLeft g ^ n) r = 0) {I : TwoSidedIdeal R} {x : R[S⁻¹]} : x ∈
    locTwoSidedIdeal hSG had I ↔ ∃ (i : R) (s : S), i ∈ I ∧ x = i /ₒ s := by
  unfold locTwoSidedIdeal; exact TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x
/-- Equality $S^{-1} I = I S^{-1}$ inside $R[S^{-1}]$. -/
theorem mem_locTwoSidedIdeal_iff_rightFrac {G : Set R} (hSG : S = Submonoid.closure G) (had : ∀ g ∈
    G, ∀ r : R, ∃ n : ℕ, (adLeft g ^ n) r = 0) {I : TwoSidedIdeal R} {x : R[S⁻¹]} : x ∈
    locTwoSidedIdeal hSG had I ↔ ∃ (i : R) (s : S), i ∈ I ∧ x = (i /ₒ (1 : S)) * ((1 : R) /ₒ s) :=
  (mem_locTwoSidedIdeal_iff hSG had).trans
    ⟨fun h ↦ locLeftSet_subset_locRightSet hSG had I h,
     fun h ↦ locRightSet_subset_locLeftSet hSG had I h⟩
/-- Under `leftRightOreRingEquiv`, `locTwoSidedIdeal` corresponds to
$S^{\mathrm{op}\,-1} I^{\mathrm{op}}$. -/
theorem leftRightOreRingEquiv_symm_mem_locTwoSidedIdeal_iff [OreLocalization.OreSet S.op] {G : Set
    R} (hSG : S = Submonoid.closure G) (had : ∀ g ∈ G, ∀ r : R, ∃ n : ℕ, (adLeft g ^ n) r = 0) {I :
    TwoSidedIdeal R} {q : ((Rᵐᵒᵖ)[S.op⁻¹])ᵐᵒᵖ} : (leftRightOreRingEquiv S).symm q ∈
    locTwoSidedIdeal hSG had I ↔ ∃ (i : Rᵐᵒᵖ) (s : S.op), i ∈ I.op ∧ q.unop = i /ₒ s := by
  rw [mem_locTwoSidedIdeal_iff_rightFrac]
  refine ⟨fun ⟨i, s, hi, heq⟩ ↦ ⟨MulOpposite.op i, ⟨MulOpposite.op s.1, s.2⟩,
    TwoSidedIdeal.mem_op_iff.mpr hi, congr_arg MulOpposite.unop ((leftRightOreRingEquiv
    S).symm.injective (heq.trans (leftRightOreRingEquiv_symm_rightFrac S i s).symm))⟩,
    fun ⟨i, s, hi, hq⟩ ↦ ⟨i.unop, ⟨s.1.unop, s.2⟩, TwoSidedIdeal.mem_op_iff.mp hi, by
      rw [MulOpposite.unop_injective hq]
      exact leftRightOreRingEquiv_symm_rightFrac S i.unop ⟨s.1.unop, s.2⟩⟩⟩
/-- `locTwoSidedIdeal` agrees with `TwoSidedIdeal.map` along `OreLocalization.numeratorRingHom`. -/
theorem locTwoSidedIdeal_eq_map {G : Set R} (hSG : S = Submonoid.closure G) (had : ∀ g ∈ G, ∀ r :
    R, ∃ n : ℕ, (adLeft g ^ n) r = 0) (I : TwoSidedIdeal R) : locTwoSidedIdeal hSG had I =
    TwoSidedIdeal.map (OreLocalization.numeratorRingHom (S := S)) I := by
  refine le_antisymm (fun x hx ↦ ?_) ?_
  · obtain ⟨i, s, hi, rfl⟩ := (mem_locTwoSidedIdeal_iff hSG had).mp hx
    rw [show (i /ₒ s : R[S⁻¹]) = ((1 : R) /ₒ s) * OreLocalization.numeratorRingHom i by
      rw [OreLocalization.numeratorRingHom_apply, OreLocalization.mul_div_one, one_mul]]
    exact TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.subset_span ⟨i, hi, rfl⟩)
  · rw [TwoSidedIdeal.map, TwoSidedIdeal.span_le]
    rintro _ ⟨i, hi, rfl⟩; exact (mem_locTwoSidedIdeal_iff hSG had).mpr ⟨i, 1, hi, rfl⟩
/-- The localized ideal $S^{-1} I$ equals $\top$ if and only if $S$ meets $I$. -/
theorem locTwoSidedIdeal_eq_top_iff {G : Set R} (hSG : S = Submonoid.closure G) (had : ∀ g ∈ G, ∀ r
    : R, ∃ n : ℕ, (adLeft g ^ n) r = 0) {I : TwoSidedIdeal R} : locTwoSidedIdeal hSG had I = ⊤ ↔ ∃
    s ∈ S, s ∈ I := by
  rw [← TwoSidedIdeal.one_mem_iff, mem_locTwoSidedIdeal_iff]
  refine ⟨fun ⟨i, s, hi, heq⟩ ↦ ?_, fun ⟨s, hsS, hsI⟩ ↦ ⟨s, ⟨s, hsS⟩, hsI,
    (OreLocalization.div_eq_one' hsS).symm⟩⟩
  rw [OreLocalization.one_def, OreLocalization.oreDiv_eq_iff] at heq; obtain ⟨u, v, hui, hus⟩ := heq
  simp only [OneMemClass.coe_one, Submonoid.smul_def, smul_eq_mul, mul_one] at hui hus
  exact ⟨(u * s : S).1, (u * s).2,
    by rw [Submonoid.coe_mul, hus, ← hui]; exact I.mul_mem_left _ _ hi⟩
/-- A two-sided ideal $I$ of $R$ is $S$-saturated if $s r \in I \implies r \in I$ for $s \in S$. -/
def IsSSaturated (S : Submonoid R) (I : TwoSidedIdeal R) : Prop :=
  ∀ s ∈ S, ∀ r : R, s * r ∈ I → r ∈ I
@[grind =] lemma isSSaturated_iff {S : Submonoid R} {I : TwoSidedIdeal R} : IsSSaturated S I ↔ ∀ s
    ∈ S, ∀ r : R, s * r ∈ I → r ∈ I := Iff.rfl
/-- Equivalence between $S$-saturation of $I$ and $S$-torsionfreeness of $R \mathbin{\!/\!} I$. -/
theorem isSSaturated_iff_quotient_torsionfree {S : Submonoid R} {I : TwoSidedIdeal R} :
    IsSSaturated S I ↔ ∀ s ∈ S, ∀ q : R ⧸ I, TwoSidedIdeal.Quotient.mk I s * q = 0 → q = 0 := by
  rw [isSSaturated_iff]; refine ⟨fun h s hs q hsq ↦ ?_, fun h s hs r hsr ↦ ?_⟩
  · obtain ⟨r, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective I q
    rw [← map_mul, TwoSidedIdeal.Quotient.eq_zero_iff_mem] at hsq
    exact TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr (h s hs r hsq)
  · refine TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp (h s hs _ ?_)
    rwa [← map_mul, TwoSidedIdeal.Quotient.eq_zero_iff_mem]
/-- Preimage `J.comap numeratorRingHom` of any two-sided ideal $J$ of $R[S^{-1}]$ is
$S$-saturated. -/
theorem isSSaturated_comap_numeratorRingHom (J : TwoSidedIdeal R[S⁻¹]) : IsSSaturated S (J.comap
    (OreLocalization.numeratorRingHom (S := S))) := by
  intro s hs r hsr; rw [TwoSidedIdeal.mem_comap] at hsr ⊢
  have hinv : (((1 : R) /ₒ (⟨s, hs⟩ : S)) : R[S⁻¹]) * OreLocalization.numeratorRingHom (S := S) s =
    1 := (OreLocalization.numeratorUnit (⟨s, hs⟩ : S)).inv_val
  rw [show OreLocalization.numeratorRingHom (S := S) r =
    ((1 : R) /ₒ (⟨s, hs⟩ : S)) * OreLocalization.numeratorRingHom (s * r) by
      rw [map_mul, ← mul_assoc, hinv, one_mul]]
  exact J.mul_mem_left _ _ hsr
/-- Contraction of $S^{-1} I$ recovers $I$ whenever $I$ is $S$-saturated. -/
theorem comap_locTwoSidedIdeal_eq_self {G : Set R} (hSG : S = Submonoid.closure G) (had : ∀ g ∈ G,
    ∀ r : R, ∃ n : ℕ, (adLeft g ^ n) r = 0) {I : TwoSidedIdeal R} (hI : IsSSaturated S I) :
    (locTwoSidedIdeal hSG had I).comap (OreLocalization.numeratorRingHom (S := S)) = I := by
  ext r; rw [TwoSidedIdeal.mem_comap, mem_locTwoSidedIdeal_iff]
  refine ⟨fun ⟨i, s, hi, heq⟩ ↦ ?_, fun hr ↦ ⟨r, 1, hr, rfl⟩⟩
  rw [OreLocalization.numeratorRingHom_apply, OreLocalization.oreDiv_eq_iff] at heq
  obtain ⟨u, v, hui, hus⟩ := heq
  simp only [OneMemClass.coe_one, Submonoid.smul_def, smul_eq_mul, mul_one] at hui hus
  exact hI (u * s).1 (u * s).2 r
    (by rw [Submonoid.coe_mul, hus, ← hui]; exact I.mul_mem_left _ _ hi)
/-- Localization of `J.comap numeratorRingHom` recovers $J$ for every two-sided ideal $J$. -/
theorem locTwoSidedIdeal_comap_eq_self {G : Set R} (hSG : S = Submonoid.closure G) (had : ∀ g ∈ G,
    ∀ r : R, ∃ n : ℕ, (adLeft g ^ n) r = 0) (J : TwoSidedIdeal R[S⁻¹]) : locTwoSidedIdeal hSG had
    (J.comap (OreLocalization.numeratorRingHom (S := S))) = J := by
  ext x; rw [mem_locTwoSidedIdeal_iff]; refine ⟨fun ⟨i, s, hi, hx⟩ ↦ ?_, fun hx ↦ ?_⟩
  · rw [TwoSidedIdeal.mem_comap] at hi
    rw [hx, show (i /ₒ s : R[S⁻¹]) = ((1 : R) /ₒ s) * OreLocalization.numeratorRingHom i by
      rw [OreLocalization.numeratorRingHom_apply, OreLocalization.mul_div_one, one_mul]]
    exact J.mul_mem_left _ _ hi
  · induction x using OreLocalization.ind with | _ r s
    refine ⟨r, s, ?_, rfl⟩; rw [TwoSidedIdeal.mem_comap, OreLocalization.numeratorRingHom_apply, ←
      OreLocalization.mul_cancel (r := r) (s := s) (t := 1)]; exact J.mul_mem_left _ _ hx
/-- Order isomorphism between $S$-saturated two-sided ideals of $R$ and two-sided ideals of
$R[S^{-1}]$. -/
def sSaturatedIdealOrderIso {G : Set R} (hSG : S = Submonoid.closure G) (had : ∀ g ∈ G, ∀ r : R, ∃
    n : ℕ, (adLeft g ^ n) r = 0) : {I : TwoSidedIdeal R // IsSSaturated S I} ≃o TwoSidedIdeal
    R[S⁻¹] :=
  OrderIso.ofHomInv
    { toFun := fun I ↦ locTwoSidedIdeal hSG had I.1
      monotone' := fun _ _ h x hx ↦ by
        obtain ⟨i, s, hi, rfl⟩ := (mem_locTwoSidedIdeal_iff hSG had).mp hx
        exact (mem_locTwoSidedIdeal_iff hSG had).mpr ⟨i, s, h hi, rfl⟩ }
    { toFun := fun J ↦ ⟨J.comap (OreLocalization.numeratorRingHom (S := S)),
        isSSaturated_comap_numeratorRingHom J⟩
      monotone' := fun _ _ h ↦ TwoSidedIdeal.comap_le_comap _ h }
    (by ext J x; exact Iff.of_eq (congr_arg (x ∈ ·) (locTwoSidedIdeal_comap_eq_self hSG had J)))
    (by ext I x; exact Iff.of_eq (congr_arg (x ∈ ·) (comap_locTwoSidedIdeal_eq_self hSG had I.2)))
@[simp, grind =] theorem sSaturatedIdealOrderIso_apply {G : Set R} (hSG : S = Submonoid.closure G)
    (had : ∀ g ∈ G, ∀ r : R, ∃ n : ℕ, (adLeft g ^ n) r = 0) (I : {I : TwoSidedIdeal R //
    IsSSaturated S I}) : sSaturatedIdealOrderIso hSG had I = locTwoSidedIdeal hSG had I.1 := (rfl)
@[simp, grind =] theorem sSaturatedIdealOrderIso_symm_apply {G : Set R} (hSG : S =
    Submonoid.closure G) (had : ∀ g ∈ G, ∀ r : R, ∃ n : ℕ, (adLeft g ^ n) r = 0) (J : TwoSidedIdeal
    R[S⁻¹]) : ((sSaturatedIdealOrderIso hSG had).symm J).1 = J.comap
    (OreLocalization.numeratorRingHom (S := S)) := (rfl)
/-- Simplicity preservation under Ore localization: if $R$ is simple and $0 \notin S$, then
$R[S^{-1}]$ is simple. -/
theorem isSimpleRing_oreLocalization [IsSimpleRing R] (hS0 : OreLocalization.IsMultiplicativeSet S)
    : IsSimpleRing R[S⁻¹] := by
  have : Nontrivial R[S⁻¹] := OreLocalization.nontrivial_iff.mpr hS0
  refine IsSimpleRing.of_eq_bot_or_eq_top fun J ↦ ?_
  rcases eq_bot_or_eq_top (J.comap (OreLocalization.numeratorRingHom (S := S))) with hbot | htop
  · refine Or.inl (le_antisymm (fun x hx ↦ ?_) bot_le)
    induction x using OreLocalization.ind with | _ r s
    have hr : r ∈ J.comap (OreLocalization.numeratorRingHom (S := S)) := by
      rw [TwoSidedIdeal.mem_comap, OreLocalization.numeratorRingHom_apply, ←
        OreLocalization.mul_cancel (r := r) (s := s) (t := 1)]; exact J.mul_mem_left _ _ hx
    rw [hbot, TwoSidedIdeal.mem_bot] at hr
    rw [hr, OreLocalization.zero_oreDiv', TwoSidedIdeal.mem_bot]
  · refine Or.inr ((TwoSidedIdeal.one_mem_iff J).mp ?_)
    have h1 : (1 : R) ∈ J.comap (OreLocalization.numeratorRingHom (S := S)) := htop ▸
      TwoSidedIdeal.mem_top R
    rwa [TwoSidedIdeal.mem_comap, map_one] at h1
end LocalizedIdeals
end AdNilpotentDenominatorSet

/-! ### 3. Localizations of derivations and the $\Delta$-locally nilpotent algebras $N_\Delta(E)$ -/

section DeltaNilpotentLocalization
/-- Canonical $K$-algebra homomorphism $\sigma : E \toₐ[K] E[S^{-1}]$. -/
def numeratorAlgHom (K : Type*) [CommRing K] {E : Type*} [Ring E] [Algebra K E] (S : Submonoid E)
    [OreLocalization.OreSet S] : E →ₐ[K] E[S⁻¹] :=
  { OreLocalization.numeratorRingHom (S := S) with commutes' := fun _ ↦ rfl }
@[simp, grind =] lemma numeratorAlgHom_apply (K : Type*) [CommRing K] {E : Type*} [Ring E] [Algebra
    K E] (S : Submonoid E) [OreLocalization.OreSet S] (e : E) : numeratorAlgHom K S e = (e /ₒ (1 :
    S) : E[S⁻¹]) := (rfl)
/-- Canonical $K$-algebra projection $\pi : E \toₐ[K] E \mathbin{\!/\!} I$. -/
def quotMkAlgHom (K : Type*) [CommRing K] {E : Type*} [Ring E] [Algebra K E] (I : TwoSidedIdeal E)
    : E →ₐ[K] E ⧸ I :=
  { TwoSidedIdeal.Quotient.mkRingHom I with
    commutes' := fun k ↦ by
      change TwoSidedIdeal.Quotient.mkRingHom I (algebraMap K E k) = Ideal.Quotient.mk I.asIdeal
        (algebraMap K E k)
      rw [TwoSidedIdeal.Quotient.coe_mkRingHom,
        TwoSidedIdeal.Quotient.idealQuotientMk_asIdeal_eq_mk] }
@[simp, grind =] lemma quotMkAlgHom_apply (K : Type*) [CommRing K] {E : Type*} [Ring E] [Algebra K
    E] (I : TwoSidedIdeal E) (e : E) : quotMkAlgHom K I e = TwoSidedIdeal.Quotient.mk I e :=
  TwoSidedIdeal.Quotient.coe_mkRingHom I ▸ rfl
variable {K E : Type*} [CommRing K] [Ring E] [Algebra K E]
/-- A $K$-linear map $\delta \in \mathrm{End}_K(E)$ is an $A$-derivation ($\delta \in
\mathrm{Der}_A(E)$) if $\delta$ is a derivation of $E$ vanishing on $A$. -/
def IsSubalgebraDerivation (A : Subalgebra K E) (δ : Module.End K E) : Prop :=
  δ ∈ TauCeti.derivationLieAlgebra K E ∧ ∀ a ∈ A, δ a = 0
@[grind =] lemma isSubalgebraDerivation_iff {A : Subalgebra K E} {δ : Module.End K E} :
    IsSubalgebraDerivation A δ ↔ (∀ x y : E, δ (x * y) = δ x * y + x * δ y) ∧ ∀ a ∈ A, δ a = 0 :=
  and_congr_left fun _ ↦ TauCeti.mem_derivationLieAlgebra
lemma IsSubalgebraDerivation.derivation {A : Subalgebra K E} {δ : Module.End K E} (h :
    IsSubalgebraDerivation A δ) : δ ∈ TauCeti.derivationLieAlgebra K E := And.left h
lemma IsSubalgebraDerivation.map_mem_eq_zero {A : Subalgebra K E} {δ : Module.End K E} (h :
    IsSubalgebraDerivation A δ) {a : E} (ha : a ∈ A) : δ a = 0 := (And.right h) a ha
/-- Equivalence between vanishing on $A$ and left $A$-linearity for derivations of $E$. -/
theorem isSubalgebraDerivation_iff_leibniz_and_map_mul_left {A : Subalgebra K E} {δ : Module.End K
    E} : IsSubalgebraDerivation A δ ↔ (∀ x y : E, δ (x * y) = δ x * y + x * δ y) ∧ ∀ a ∈ A, ∀ e :
    E, δ (a * e) = a * δ e := by
  rw [isSubalgebraDerivation_iff]
  refine and_congr_right fun hleib ↦ ⟨fun hA a ha e ↦ ?_, fun hmul a ha ↦ ?_⟩
  · rw [hleib a e, hA a ha, zero_mul, zero_add]
  · have h1 : δ 1 = 0 := by simpa using hleib 1 1
    simpa [h1] using hmul a ha 1
/-- Filtration component $N_\Delta(E)_i = \{e \in E \mid \Delta^{i+1}(e) = 0\}$. -/
@[expose] def deltaNilpotentComp (Δ : Set (Module.End K E)) (i : ℕ) : Submodule K E :=
  Module.End.wordKer (Subtype.val : Δ → Module.End K E) (i + 1)
@[grind =] theorem mem_deltaNilpotentComp_iff {Δ : Set (Module.End K E)} {i : ℕ} {e : E} : e ∈
    deltaNilpotentComp Δ i ↔ ∀ w : List (Module.End K E), (∀ δ ∈ w, δ ∈ Δ) → w.length = i + 1 →
    w.prod e = 0 := by
  rw [deltaNilpotentComp, Module.End.mem_wordKer_iff]
  refine ⟨fun h w hw hlen ↦ ?_, fun h w hlen ↦ h (w.map Subtype.val)
    (fun _ hδ ↦ by obtain ⟨d, _, rfl⟩ := List.mem_map.mp hδ; exact d.2) (by simpa using hlen)⟩
  let w' : List Δ := w.pmap (fun δ hδ ↦ ⟨δ, hδ⟩) hw
  have hmap : w'.map Subtype.val = w := by simp [w', List.map_pmap]
  simpa [hmap] using h w' (by simp [w', hlen])
@[simp, grind =] theorem mem_deltaNilpotentComp_zero_iff {Δ : Set (Module.End K E)} {e : E} : e ∈
    deltaNilpotentComp Δ 0 ↔ ∀ δ ∈ Δ, δ e = 0 := by
  rw [deltaNilpotentComp, Module.End.mem_wordKer_succ]; simp [Subtype.forall]
@[simp, grind =] theorem mem_deltaNilpotentComp_succ_iff {Δ : Set (Module.End K E)} {i : ℕ} {e : E}
    : e ∈ deltaNilpotentComp Δ (i + 1) ↔ ∀ δ ∈ Δ, δ e ∈ deltaNilpotentComp Δ i := by
  rw [deltaNilpotentComp, deltaNilpotentComp, Module.End.mem_wordKer_succ]; exact Subtype.forall
/-- Monotonicity of the filtration $N_\Delta(E)_i \le N_\Delta(E)_j$ for $i \le j$. -/
theorem deltaNilpotentComp_mono (Δ : Set (Module.End K E)) : Monotone (deltaNilpotentComp Δ) :=
  fun _ _ hij ↦ Module.End.monotone_wordKer _ (Nat.add_le_add_right hij 1)
/-- Multiplicative compatibility $N_\Delta(E)_i \cdot N_\Delta(E)_j \subseteq N_\Delta(E)_{i+j}$. -/
theorem mul_mem_deltaNilpotentComp {Δ : Set (Module.End K E)} (hΔ : ∀ δ ∈ Δ, δ ∈
    TauCeti.derivationLieAlgebra K E) {i j : ℕ} {x y : E} (hx : x ∈ deltaNilpotentComp Δ i) (hy : y
    ∈ deltaNilpotentComp Δ j) : x * y ∈ deltaNilpotentComp Δ (i + j) := by
  suffices ∀ n i j (x y : E), i + j = n → x ∈ deltaNilpotentComp Δ i →
      y ∈ deltaNilpotentComp Δ j → x * y ∈ deltaNilpotentComp Δ n from
    this (i + j) i j x y rfl hx hy
  intro n; induction n with
  | zero =>
    rintro ⟨_ | _⟩ ⟨_ | _⟩ x y _ hx hy <;> try omega
    rw [mem_deltaNilpotentComp_zero_iff] at hx hy ⊢; intro δ hδ
    rw [TauCeti.mem_derivationLieAlgebra.mp (hΔ δ hδ) x y, hx δ hδ, hy δ hδ, zero_mul, mul_zero,
      add_zero]
  | succ n ih =>
    intro i j x y _ hx hy; rw [mem_deltaNilpotentComp_succ_iff]; intro δ hδ
    rw [TauCeti.mem_derivationLieAlgebra.mp (hΔ δ hδ) x y]
    rcases i with _ | i <;> rcases j with _ | j
    · omega
    · rw [mem_deltaNilpotentComp_zero_iff.mp hx δ hδ, zero_mul, zero_add]
      exact ih 0 j x (δ y) (by omega) hx (mem_deltaNilpotentComp_succ_iff.mp hy δ hδ)
    · rw [mem_deltaNilpotentComp_zero_iff.mp hy δ hδ, mul_zero, add_zero]
      exact ih i 0 (δ x) y (by omega) (mem_deltaNilpotentComp_succ_iff.mp hx δ hδ) hy
    · exact Submodule.add_mem _
        (ih i (j + 1) (δ x) y (by omega) (mem_deltaNilpotentComp_succ_iff.mp hx δ hδ) hy)
        (ih (i + 1) j x (δ y) (by omega) hx (mem_deltaNilpotentComp_succ_iff.mp hy δ hδ))
/-- For $\Delta \subseteq \mathrm{Der}_A(E)$, the subalgebra $A$ lies in $N_\Delta(E)_0$. -/
theorem subalgebra_le_deltaNilpotentComp_zero {A : Subalgebra K E} {Δ : Set (Module.End K E)} (hΔ :
    ∀ δ ∈ Δ, IsSubalgebraDerivation A δ) {a : E} (ha : a ∈ A) : a ∈ deltaNilpotentComp Δ 0 :=
  mem_deltaNilpotentComp_zero_iff.mpr fun δ hδ ↦ (hΔ δ hδ).map_mem_eq_zero ha
/-- Left $A$-action stability of $N_\Delta(E)_i$ when $\Delta \subseteq \mathrm{Der}_A(E)$. -/
theorem left_mul_mem_deltaNilpotentComp {A : Subalgebra K E} {Δ : Set (Module.End K E)} (hΔ : ∀ δ ∈
    Δ, IsSubalgebraDerivation A δ) {a : E} (ha : a ∈ A) {i : ℕ} {x : E} (hx : x ∈
    deltaNilpotentComp Δ i) : a * x ∈ deltaNilpotentComp Δ i := by
  simpa using mul_mem_deltaNilpotentComp (fun δ hδ ↦ (hΔ δ hδ).derivation)
    (subalgebra_le_deltaNilpotentComp_zero hΔ ha) hx
/-- Subalgebra $N_\Delta(E)_0$ of $\Delta$-constants acting on each filtration piece. -/
@[expose] def constSubalgebra {Δ : Set (Module.End K E)} (hΔ : ∀ δ ∈ Δ, δ ∈
    TauCeti.derivationLieAlgebra K E) : Subalgebra K E :=
  (deltaNilpotentComp Δ 0).toSubalgebra
    (mem_deltaNilpotentComp_zero_iff.mpr fun δ hδ ↦
      by simpa using TauCeti.derivationLieAlgebra.map_algebraMap ⟨δ, hΔ δ hδ⟩ (1 : K))
    fun _ _ hx hy ↦ by simpa using mul_mem_deltaNilpotentComp hΔ hx hy
/-- $\Delta$-locally nilpotent $K$-subalgebra $N_\Delta(E) = \bigcup_{i \ge 0} N_\Delta(E)_i$. -/
@[expose] def deltaNilpotentSubalgebra {Δ : Set (Module.End K E)} (hΔ : ∀ δ ∈ Δ, δ ∈
    TauCeti.derivationLieAlgebra K E) : Subalgebra K E :=
  (⨆ i : ℕ, deltaNilpotentComp Δ i).toSubalgebra
    ((Submodule.mem_iSup_of_directed _ (deltaNilpotentComp_mono Δ).directed_le).mpr
      ⟨0, (constSubalgebra hΔ).one_mem⟩)
    fun _ _ hx hy ↦ by
      rw [Submodule.mem_iSup_of_directed _ (deltaNilpotentComp_mono Δ).directed_le] at hx hy ⊢
      obtain ⟨i, hi⟩ := hx; obtain ⟨j, hj⟩ := hy; exact ⟨i + j, mul_mem_deltaNilpotentComp hΔ hi hj⟩
@[simp, grind =] theorem mem_deltaNilpotentSubalgebra_iff {Δ : Set (Module.End K E)} (hΔ : ∀ δ ∈ Δ,
    δ ∈ TauCeti.derivationLieAlgebra K E) {e : E} : e ∈ deltaNilpotentSubalgebra hΔ ↔ ∃ i : ℕ, e ∈
    deltaNilpotentComp Δ i :=
  Submodule.mem_iSup_of_directed _ (deltaNilpotentComp_mono Δ).directed_le
/-- Inclusion $A \le N_\Delta(E)$ when $\Delta \subseteq \mathrm{Der}_A(E)$. -/
theorem le_deltaNilpotentSubalgebra {A : Subalgebra K E} {Δ : Set (Module.End K E)} (hΔ : ∀ δ ∈ Δ,
    IsSubalgebraDerivation A δ) : A ≤ deltaNilpotentSubalgebra (fun δ hδ ↦ (hΔ δ hδ).derivation) :=
  fun _ ha ↦ (mem_deltaNilpotentSubalgebra_iff _).mpr
    ⟨0, subalgebra_le_deltaNilpotentComp_zero hΔ ha⟩
/-- Left action of `constSubalgebra` ($N_\Delta(E)_0$) on $N_\Delta(E)_i$. -/
instance instModuleConstSubalgebraDeltaNilpotentComp {Δ : Set (Module.End K E)} (hΔ : ∀ δ ∈ Δ, δ ∈
    TauCeti.derivationLieAlgebra K E) (i : ℕ) : Module (constSubalgebra hΔ) (deltaNilpotentComp Δ
    i) :=
  { smul := fun c x ↦ ⟨(c : E) * (x : E), by simpa using mul_mem_deltaNilpotentComp hΔ c.2 x.2⟩
    one_smul := fun x ↦ Subtype.ext (one_mul (x : E)), smul_zero := fun _ ↦ Subtype.ext (mul_zero _)
    mul_smul := fun c₁ c₂ x ↦ Subtype.ext (mul_assoc (c₁ : E) (c₂ : E) (x : E))
    smul_add := fun _ _ _ ↦ Subtype.ext (mul_add _ _ _)
    add_smul := fun _ _ _ ↦ Subtype.ext (add_mul _ _ _)
    zero_smul := fun _ ↦ Subtype.ext (zero_mul _) }
/-- Scalar tower $K \to N_\Delta(E)_0 \to N_\Delta(E)_i$. -/
instance instIsScalarTowerConstSubalgebra {Δ : Set (Module.End K E)} (hΔ : ∀ δ ∈ Δ, δ ∈
    TauCeti.derivationLieAlgebra K E) (i : ℕ) : IsScalarTower K (constSubalgebra hΔ)
    (deltaNilpotentComp Δ i) where
  smul_assoc k c x := Subtype.ext (smul_mul_assoc k (c : E) (x : E))
/-- Restricted submonoid $S \cap N_\Delta(E)$ inside `deltaNilpotentSubalgebra`. -/
@[expose] def submonoidInDeltaNilpotent {Δ : Set (Module.End K E)} (hΔ : ∀ δ ∈ Δ, δ ∈
    TauCeti.derivationLieAlgebra K E) (S : Submonoid E) : Submonoid (deltaNilpotentSubalgebra hΔ)
    := S.comap (deltaNilpotentSubalgebra hΔ).val
/-- Restricted submonoid $S \cap N_\Delta(E)_0$ inside `constSubalgebra`. -/
@[expose] def submonoidInConstSubalgebra {Δ : Set (Module.End K E)} (hΔ : ∀ δ ∈ Δ, δ ∈
    TauCeti.derivationLieAlgebra K E) (S : Submonoid E) : Submonoid (constSubalgebra hΔ) := S.comap
    (constSubalgebra hΔ).val
private lemma derivation_mul_const_left {δ : Module.End K E} (hδ : δ ∈ TauCeti.derivationLieAlgebra
    K E) {c : E} (hc : δ c = 0) (e : E) : δ (c * e) = c * δ e := by
  rw [TauCeti.mem_derivationLieAlgebra.mp hδ c e, hc, zero_mul, zero_add]
private lemma derivation_mul_const_right {δ : Module.End K E} (hδ : δ ∈
    TauCeti.derivationLieAlgebra K E) {c : E} (hc : δ c = 0) (e : E) : δ (e * c) = δ e * c := by
  rw [TauCeti.mem_derivationLieAlgebra.mp hδ e c, hc, mul_zero, add_zero]
private lemma word_prod_mul_const_left {Δ : Set (Module.End K E)} (hΔ : ∀ δ ∈ Δ, δ ∈
    TauCeti.derivationLieAlgebra K E) {c : E} (hc : c ∈ deltaNilpotentComp Δ 0) {w : List
    (Module.End K E)} (hw : ∀ δ ∈ w, δ ∈ Δ) (e : E) : w.prod (c * e) = c * w.prod e := by
  induction w with
  | nil => simp
  | cons δ w ih =>
    have hδ := hw δ List.mem_cons_self; simp only [List.prod_cons, mul_apply_eq_comp]
    rw [ih (fun d hd ↦ hw d (List.mem_cons_of_mem δ hd)), derivation_mul_const_left (hΔ δ hδ)
      (mem_deltaNilpotentComp_zero_iff.mp hc δ hδ)]
private lemma word_prod_mul_const_right {Δ : Set (Module.End K E)} (hΔ : ∀ δ ∈ Δ, δ ∈
    TauCeti.derivationLieAlgebra K E) {c : E} (hc : c ∈ deltaNilpotentComp Δ 0) {w : List
    (Module.End K E)} (hw : ∀ δ ∈ w, δ ∈ Δ) (e : E) : w.prod (e * c) = w.prod e * c := by
  induction w with
  | nil => simp
  | cons δ w ih =>
    have hδ := hw δ List.mem_cons_self; simp only [List.prod_cons, mul_apply_eq_comp]
    rw [ih (fun d hd ↦ hw d (List.mem_cons_of_mem δ hd)), derivation_mul_const_right (hΔ δ hδ)
      (mem_deltaNilpotentComp_zero_iff.mp hc δ hδ)]
private lemma isLeftDenominatorSetWith_subalgebra {B : Subalgebra K E} {S : Submonoid E} {I :
    TwoSidedIdeal E} (hS : OreLocalization.IsLeftDenominatorSetWith S I) (hSB : (S : Set E) ⊆ B)
    (hore : OreLocalization.SatisfiesLeftOre (S.comap B.val)) :
    OreLocalization.IsLeftDenominatorSetWith (S.comap B.val) (I.comap B.val.toRingHom) := by
  refine ⟨⟨fun h0 ↦ hS.1.zero_notMem h0, hore, fun b ⟨s, hbs⟩ ↦ ?_⟩, fun b ↦ ?_⟩
  · have hsE : (s.1 : E) ∈ S := s.2
    obtain ⟨t, ht⟩ := hS.1.rightTorsionSet_subset ⟨⟨s.1.1, hsE⟩, congr_arg Subtype.val hbs⟩
    exact ⟨⟨⟨t.1, hSB t.2⟩, t.2⟩, Subtype.ext ht⟩
  · rw [TwoSidedIdeal.mem_comap]; change (b : E) ∈ I ↔ _; rw [hS.2 (b : E)]
    refine ⟨fun ⟨t, ht⟩ ↦ ⟨⟨⟨t.1, hSB t.2⟩, t.2⟩, Subtype.ext ht⟩, fun ⟨s, hs⟩ ↦ ?_⟩
    have hsE : (s.1 : E) ∈ S := s.2; exact ⟨⟨s.1.1, hsE⟩, congr_arg Subtype.val hs⟩

/-! #### Localized derivations on $S^{-1} E$ ($S \subseteq N_\Delta(E)_0$) -/

section LocalizedDerivation
variable {S : Submonoid E} [OreLocalization.OreSet S]
/-- Extension $\tilde{\delta} \in \mathrm{End}_K(S^{-1} E)$ of a derivation $\delta$ killing $S$. -/
def locDerivation {δ : Module.End K E} (hδ : δ ∈ TauCeti.derivationLieAlgebra K E) (hSδ : ∀ s ∈ S,
    δ s = 0) : Module.End K E[S⁻¹] where
  toFun := OreLocalization.liftExpand (fun e s ↦ (δ e /ₒ s : E[S⁻¹])) fun e t s hts ↦ by
    simp only [smul_eq_mul]
    have hts0 : δ t * (s : E) = 0 := by
      have h0 := hSδ _ hts; rwa [derivation_mul_const_right hδ (hSδ _ s.2)] at h0
    obtain ⟨u, hu⟩ := OreLocalization.ore_right_cancel (δ t) 0 s (by simpa using hts0)
    have hu0 : (u : E) * δ t = 0 := by simpa using hu
    rw [OreLocalization.oreDiv_eq_iff]; refine ⟨u, (u : E) * t, ?_, by simp [mul_assoc]⟩
    simp only [Submonoid.smul_def, smul_eq_mul]
    rw [TauCeti.mem_derivationLieAlgebra.mp hδ t e, mul_add, ← mul_assoc (u : E) (δ t) e, hu0,
      zero_mul, zero_add, mul_assoc]
  map_add' x y := by
    induction x using OreLocalization.ind with | _ e₁ s₁
    induction y using OreLocalization.ind with | _ e₂ s₂
    rcases OreLocalization.oreDivAddChar' e₁ e₂ s₁ s₂ with ⟨r, s, hrs, hadd⟩
    rw [hadd]; simp only [OreLocalization.liftExpand_of, Submonoid.smul_def, smul_eq_mul]
    have hr0 : δ r * (s₂ : E) = 0 := by
      have h0 := hSδ _ (s * s₁).2
      rwa [Submonoid.coe_mul, hrs, derivation_mul_const_right hδ (hSδ _ s₂.2)] at h0
    obtain ⟨u, hu⟩ := OreLocalization.ore_right_cancel (δ r) 0 s₂ (by simpa using hr0)
    have hu0 : (u : E) * δ r = 0 := by simpa using hu
    rw [map_add, derivation_mul_const_left hδ (hSδ _ s.2), TauCeti.mem_derivationLieAlgebra.mp hδ r
      e₂, OreLocalization.oreDiv_add_char s₁ s₂ r s hrs]
    simp only [Submonoid.smul_def, smul_eq_mul, OreLocalization.oreDiv_eq_iff]
    refine ⟨u, u, ?_, rfl⟩
    rw [mul_add, mul_add, mul_add, ← mul_assoc (u : E) (δ r) e₂, hu0, zero_mul, zero_add]
  map_smul' k x := by
    induction x using OreLocalization.ind with | _ e s
    rw [RingHom.id_apply, OreLocalization.liftExpand_of, ← OreLocalization.smul_one_oreDiv_one_smul
      k (e /ₒ s), ← OreLocalization.smul_one_oreDiv_one_smul k (δ e /ₒ s)]
    have hcomm : (s : E) * (k • (1 : E)) = (k • (1 : E)) * (s : E) := by
      rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
    change OreLocalization.liftExpand _ _ (((k • (1 : E)) /ₒ (1 : S)) * (e /ₒ s)) = ((k • (1 : E))
      /ₒ (1 : S)) * (δ e /ₒ s)
    rw [OreLocalization.oreDiv_mul_char (k • (1 : E)) e 1 s (k • (1 : E)) s hcomm,
      OreLocalization.oreDiv_mul_char (k • (1 : E)) (δ e) 1 s (k • (1 : E)) s hcomm, mul_one,
      OreLocalization.liftExpand_of, smul_mul_assoc, one_mul, map_smul, smul_mul_assoc, one_mul]
@[simp, grind =] theorem locDerivation_oreDiv {δ : Module.End K E} (hδ : δ ∈
    TauCeti.derivationLieAlgebra K E) (hSδ : ∀ s ∈ S, δ s = 0) (e : E) (s : S) : locDerivation (S
    := S) hδ hSδ (e /ₒ s) = δ e /ₒ s := (rfl)
@[grind =] theorem locDerivation_numeratorAlgHom {δ : Module.End K E} (hδ : δ ∈
    TauCeti.derivationLieAlgebra K E) (hSδ : ∀ s ∈ S, δ s = 0) (e : E) : locDerivation (S := S) hδ
    hSδ (numeratorAlgHom K S e) = numeratorAlgHom K S (δ e) := (rfl)
/-- `locDerivation` is a $K$-derivation of $E[S^{-1}]$. -/
theorem locDerivation_mem_derivationLieAlgebra {δ : Module.End K E} (hδ : δ ∈
    TauCeti.derivationLieAlgebra K E) (hSδ : ∀ s ∈ S, δ s = 0) : locDerivation (S := S) hδ hSδ ∈
    TauCeti.derivationLieAlgebra K E[S⁻¹] := by
  rw [TauCeti.mem_derivationLieAlgebra]; intro x y
  induction x using OreLocalization.ind with | _ e₁ s₁
  induction y using OreLocalization.ind with | _ e₂ s₂
  rcases OreLocalization.oreDivMulChar' e₁ e₂ s₁ s₂ with ⟨r, s, hrs, hmul⟩
  rw [hmul, locDerivation_oreDiv, locDerivation_oreDiv, locDerivation_oreDiv]
  have hdiff : (s : E) * δ e₁ = δ r * (s₂ : E) := by
    have h1 := congr_arg δ hrs
    rwa [derivation_mul_const_left hδ (hSδ _ s.2), derivation_mul_const_right hδ (hSδ _ s₂.2)] at h1
  rw [OreLocalization.oreDiv_mul_char (δ e₁) e₂ s₁ s₂ (δ r) s hdiff,
    OreLocalization.oreDiv_mul_char e₁ (δ e₂) s₁ s₂ r s hrs, OreLocalization.add_oreDiv,
    TauCeti.mem_derivationLieAlgebra.mp hδ r e₂]
/-- Every $A$-derivation killing $S$ extends to an $A.\mathrm{map}(\sigma)$-derivation of
$E[S^{-1}]$. -/
theorem isSubalgebraDerivation_locDerivation {A : Subalgebra K E} {δ : Module.End K E} (hδ :
    IsSubalgebraDerivation A δ) (hSδ : ∀ s ∈ S, δ s = 0) : IsSubalgebraDerivation (A.map
    (numeratorAlgHom K S)) (locDerivation (S := S) hδ.derivation hSδ) := by
  refine ⟨locDerivation_mem_derivationLieAlgebra hδ.derivation hSδ, fun _ ⟨a, ha, h⟩ ↦ ?_⟩
  rw [← h]; change locDerivation (S := S) hδ.derivation hSδ (numeratorAlgHom K S a) = 0
  rw [locDerivation_numeratorAlgHom, hδ.map_mem_eq_zero ha, map_zero]
/-- Uniqueness of the localized derivation $\tilde{\delta}$. -/
theorem locDerivation_unique {δ : Module.End K E} (hδ : δ ∈ TauCeti.derivationLieAlgebra K E) (hSδ
    : ∀ s ∈ S, δ s = 0) {D : Module.End K E[S⁻¹]} (hD : D ∈ TauCeti.derivationLieAlgebra K E[S⁻¹])
    (hcomm : ∀ e : E, D (numeratorAlgHom K S e) = numeratorAlgHom K S (δ e)) : D = locDerivation (S
    := S) hδ hSδ := by
  ext q; induction q using OreLocalization.ind with | _ e s
  have hDs : D (numeratorAlgHom K S (s : E)) = 0 := by rw [hcomm, hSδ _ s.2, map_zero]
  have hcomm' := hcomm e; rw [numeratorAlgHom_apply, numeratorAlgHom_apply] at hcomm'
  have hleib := TauCeti.mem_derivationLieAlgebra.mp hD (numeratorAlgHom K S (s : E)) (e /ₒ s)
  rw [hDs, zero_mul, zero_add, numeratorAlgHom_apply, OreLocalization.mul_cancel (r := e) (s := s)
    (t := 1), hcomm'] at hleib
  refine (OreLocalization.numeratorUnit s).isUnit.mul_left_cancel ?_
  change ((s : E) /ₒ (1 : S)) * D (e /ₒ s) = ((s : E) /ₒ 1) * (δ e /ₒ s)
  rw [← hleib]; exact (OreLocalization.mul_cancel (r := δ e) (s := s) (t := 1)).symm
/-- Localized derivation set $\tilde{\Delta} \subseteq \mathrm{End}_K(S^{-1} E)$. -/
@[expose] def locDelta {Δ : Set (Module.End K E)} (hΔ : ∀ δ ∈ Δ, δ ∈ TauCeti.derivationLieAlgebra K
    E) (hS0 : (S : Set E) ⊆ deltaNilpotentComp Δ 0) : Set (Module.End K E[S⁻¹]) :=
  Set.range fun d : Δ ↦ locDerivation (S := S) (hΔ d.1 d.2)
    (fun _ hs ↦ mem_deltaNilpotentComp_zero_iff.mp (hS0 hs) d.1 d.2)
/-- Every element of `locDelta` is a $K$-derivation of $E[S^{-1}]$. -/
theorem locDelta_subset_derivationLieAlgebra {Δ : Set (Module.End K E)} (hΔ : ∀ δ ∈ Δ, δ ∈
    TauCeti.derivationLieAlgebra K E) (hS0 : (S : Set E) ⊆ deltaNilpotentComp Δ 0) : ∀ D ∈ locDelta
    (S := S) hΔ hS0, D ∈ TauCeti.derivationLieAlgebra K E[S⁻¹] := by
  rintro _ ⟨d, rfl⟩; exact locDerivation_mem_derivationLieAlgebra _ _
/-- Every element of `locDelta` is an $A.\mathrm{map}(\sigma)$-derivation of $E[S^{-1}]$. -/
theorem isSubalgebraDerivation_of_mem_locDelta {A : Subalgebra K E} {Δ : Set (Module.End K E)} (hΔ
    : ∀ δ ∈ Δ, IsSubalgebraDerivation A δ) (hS0 : (S : Set E) ⊆ deltaNilpotentComp Δ 0) : ∀ D ∈
    locDelta (S := S) (fun δ hδ ↦ (hΔ δ hδ).derivation) hS0,
      IsSubalgebraDerivation (A.map (numeratorAlgHom K S)) D := by
  rintro _ ⟨d, rfl⟩; exact isSubalgebraDerivation_locDerivation (hΔ d.1 d.2) _
private lemma locDelta_word_oreDiv {Δ : Set (Module.End K E)} (hΔ : ∀ δ ∈ Δ, δ ∈
    TauCeti.derivationLieAlgebra K E) (hS0 : (S : Set E) ⊆ deltaNilpotentComp Δ 0) (w : List Δ) (e
    : E) (s : S) : (w.map fun d : Δ ↦ locDerivation (S := S) (hΔ d.1 d.2)
      (fun _ ht ↦ mem_deltaNilpotentComp_zero_iff.mp (hS0 ht) d.1 d.2)).prod (e /ₒ s) =
      (w.map Subtype.val).prod e /ₒ s := by
  induction w with
  | nil => simp
  | cons d w ih =>
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]; rw [ih, locDerivation_oreDiv]
/-- Characterization of $e /_{\mathrm{o}} s \in N_{\tilde{\Delta}}(S^{-1} E)_i$ via left
$S$-torsion of $\Delta$-words of length $i + 1$. -/
theorem oreDiv_mem_locDeltaNilpotentComp_iff {Δ : Set (Module.End K E)} (hΔ : ∀ δ ∈ Δ, δ ∈
    TauCeti.derivationLieAlgebra K E) (hS0 : (S : Set E) ⊆ deltaNilpotentComp Δ 0) {i : ℕ} {e : E}
    {s : S} : (e /ₒ s : E[S⁻¹]) ∈ deltaNilpotentComp (locDelta (S := S) hΔ hS0) i ↔
      ∀ w : List (Module.End K E), (∀ δ ∈ w, δ ∈ Δ) → w.length = i + 1 →
        w.prod e ∈ OreLocalization.leftTorsionSet S := by
  let f : Δ → Module.End K E[S⁻¹] := fun d ↦ locDerivation (S := S) (hΔ d.1 d.2)
    (fun _ ht ↦ mem_deltaNilpotentComp_zero_iff.mp (hS0 ht) d.1 d.2)
  rw [mem_deltaNilpotentComp_iff]; constructor
  · intro h w hw hlen; let w' : List Δ := w.pmap (fun δ hδ ↦ ⟨δ, hδ⟩) hw
    have hzero := h (w'.map f) (fun D hD ↦ by obtain ⟨d, _, rfl⟩ := List.mem_map.mp hD; exact ⟨d,
      rfl⟩) (by simp [w', hlen])
    rw [locDelta_word_oreDiv hΔ hS0 w' e s, show w'.map Subtype.val = w by simp [w',
      List.map_pmap]] at hzero
    exact OreLocalization.oreDiv_eq_zero_iff_mem_leftTorsionSet.mp hzero
  · intro h W hW hlen
    have hex : ∃ w' : List Δ, w'.map f = W := by
      clear hlen; induction W with
      | nil => exact ⟨[], rfl⟩
      | cons D W ih =>
        obtain ⟨d, rfl⟩ := hW D List.mem_cons_self
        obtain ⟨w', rfl⟩ := ih (fun D' hD' ↦ hW D' (List.mem_cons_of_mem _ hD'))
        exact ⟨d :: w', rfl⟩
    obtain ⟨w', rfl⟩ := hex
    have htor := h (w'.map Subtype.val)
      (fun δ hδ ↦ by obtain ⟨d, _, rfl⟩ := List.mem_map.mp hδ; exact d.2) (by simpa using hlen)
    rw [locDelta_word_oreDiv hΔ hS0 w' e s]
    exact OreLocalization.oreDiv_eq_zero_iff_mem_leftTorsionSet.mpr htor
/-- Every fraction $n /_{\mathrm{o}} s$ ($n \in N_\Delta(E)_i$) lies in
$N_{\tilde{\Delta}}(S^{-1} E)_i$. -/
theorem oreDiv_mem_locDeltaNilpotentComp_of_mem {Δ : Set (Module.End K E)} (hΔ : ∀ δ ∈ Δ, δ ∈
    TauCeti.derivationLieAlgebra K E) (hS0 : (S : Set E) ⊆ deltaNilpotentComp Δ 0) {i : ℕ} {n : E}
    (hn : n ∈ deltaNilpotentComp Δ i) (s : S) : (n /ₒ s : E[S⁻¹]) ∈ deltaNilpotentComp (locDelta (S
    := S) hΔ hS0) i := by
  rw [oreDiv_mem_locDeltaNilpotentComp_iff]
  intro w hw hlen; rw [(mem_deltaNilpotentComp_iff.mp hn) w hw hlen]; exact ⟨1, by simp⟩
/-- Universal $K$-algebra homomorphism $S^{-1} N_\Delta(E) \toₐ[K] S^{-1} E$. -/
noncomputable def locSubalgebraToAmbientAlgHom {Δ : Set (Module.End K E)} (hΔ : ∀ δ ∈ Δ, δ ∈
    TauCeti.derivationLieAlgebra K E) [OreLocalization.OreSet (submonoidInDeltaNilpotent hΔ S)] :
    (deltaNilpotentSubalgebra hΔ)[(submonoidInDeltaNilpotent hΔ S)⁻¹] →ₐ[K] E[S⁻¹] :=
  let f : deltaNilpotentSubalgebra hΔ →+* E[S⁻¹] :=
    (OreLocalization.numeratorRingHom (S := S)).comp (deltaNilpotentSubalgebra hΔ).val.toRingHom
  let fS : submonoidInDeltaNilpotent hΔ S →* (E[S⁻¹])ˣ :=
    { toFun := fun s ↦ OreLocalization.numeratorUnit (S := S) ⟨s.1.1, s.2⟩
      map_one' := Units.ext OreLocalization.one_def.symm
      map_mul' := fun _ _ ↦ Units.ext OreLocalization.mul_div_one.symm }
  { OreLocalization.universalHom f fS (fun _ ↦ rfl) with
    commutes' := fun _ ↦ OreLocalization.universalHom_commutes f fS (fun _ ↦ rfl) }
@[simp, grind =] theorem locSubalgebraToAmbientAlgHom_oreDiv {Δ : Set (Module.End K E)} (hΔ : ∀ δ ∈
    Δ, δ ∈ TauCeti.derivationLieAlgebra K E) [OreLocalization.OreSet (submonoidInDeltaNilpotent hΔ
    S)] (n : deltaNilpotentSubalgebra hΔ) (s : submonoidInDeltaNilpotent hΔ S) :
    locSubalgebraToAmbientAlgHom (S := S) hΔ (n /ₒ s) = (n : E) /ₒ ⟨s.1.1, s.2⟩ := by
  change (((1 : E) /ₒ (⟨s.1.1, s.2⟩ : S)) : E[S⁻¹]) * ((n : E) /ₒ (1 : S)) = _
  rw [OreLocalization.mul_div_one, one_mul]
/-- Injectivity of `locSubalgebraToAmbientAlgHom` when $S \subseteq N_\Delta(E)_0$. -/
theorem locSubalgebraToAmbientAlgHom_injective {Δ : Set (Module.End K E)} (hΔ : ∀ δ ∈ Δ, δ ∈
    TauCeti.derivationLieAlgebra K E) (hS0 : (S : Set E) ⊆ deltaNilpotentComp Δ 0)
    [OreLocalization.OreSet (submonoidInDeltaNilpotent hΔ S)] : Function.Injective
    (locSubalgebraToAmbientAlgHom (S := S) hΔ) := by
  rw [injective_iff_map_eq_zero]; refine OreLocalization.ind fun n s h0 ↦ ?_
  rw [locSubalgebraToAmbientAlgHom_oreDiv, OreLocalization.oreDiv_eq_zero_iff_mem_leftTorsionSet]
    at h0
  obtain ⟨t, ht⟩ := h0; exact OreLocalization.oreDiv_eq_zero_iff_mem_leftTorsionSet.mpr ⟨⟨⟨t.1,
    (mem_deltaNilpotentSubalgebra_iff hΔ).mpr ⟨0, hS0 t.2⟩⟩, t.2⟩, Subtype.ext ht⟩
private noncomputable def locDeltaNilpotentAlgEquivOfSurj {Δ : Set (Module.End K E)} (hΔ : ∀ δ ∈ Δ,
    δ ∈ TauCeti.derivationLieAlgebra K E) (hS0 : (S : Set E) ⊆ deltaNilpotentComp Δ 0)
    [OreLocalization.OreSet (submonoidInDeltaNilpotent hΔ S)] (hsurj : ∀ y ∈
    deltaNilpotentSubalgebra (locDelta_subset_derivationLieAlgebra (S := S) hΔ hS0),
      ∃ (n : deltaNilpotentSubalgebra hΔ) (s : submonoidInDeltaNilpotent hΔ S),
        y = (n : E) /ₒ ⟨s.1.1, s.2⟩) :
    (deltaNilpotentSubalgebra hΔ)[(submonoidInDeltaNilpotent hΔ S)⁻¹] ≃ₐ[K]
      deltaNilpotentSubalgebra (locDelta_subset_derivationLieAlgebra (S := S) hΔ hS0) :=
  AlgEquiv.ofBijective
    ((locSubalgebraToAmbientAlgHom (S := S) hΔ).codRestrict _ <| OreLocalization.ind fun n s ↦ by
      rw [locSubalgebraToAmbientAlgHom_oreDiv, mem_deltaNilpotentSubalgebra_iff]
      obtain ⟨i, hi⟩ := (mem_deltaNilpotentSubalgebra_iff hΔ).mp n.2
      exact ⟨i, oreDiv_mem_locDeltaNilpotentComp_of_mem hΔ hS0 hi ⟨s.1.1, s.2⟩⟩)
    ⟨fun _ _ hxy ↦ locSubalgebraToAmbientAlgHom_injective hΔ hS0 (congr_arg Subtype.val hxy),
     fun ⟨y, hy⟩ ↦ by
      obtain ⟨n, s, rfl⟩ := hsurj y hy
      exact ⟨n /ₒ s, Subtype.ext (locSubalgebraToAmbientAlgHom_oreDiv hΔ n s)⟩⟩
private lemma smul_oreDiv_const {R₀ X : Type*} [Ring R₀] [Algebra K R₀] [AddCommGroup X] [Module K
    X] [Module R₀ X] [IsScalarTower K R₀ X] {T : Submonoid R₀} [OreLocalization.OreSet T] (k : K)
    (x : X) (s : T) : k • (x /ₒ s : X[T⁻¹]) = (k • x) /ₒ s := by
  rw [← OreLocalization.smul_one_oreDiv_one_smul k (x /ₒ s)]
  have hcomm : (s : R₀) * (k • (1 : R₀)) = (k • (1 : R₀)) * (s : R₀) := by
    rw [← Algebra.algebraMap_eq_smul_one, (Algebra.commutes k (s : R₀)).symm]
  rw [OreLocalization.oreDiv_smul_char (k • (1 : R₀)) x 1 s (k • (1 : R₀)) s hcomm, mul_one,
    smul_one_smul]
private noncomputable def locCompToTargetLinearMap {Δ : Set (Module.End K E)} (hΔ : ∀ δ ∈ Δ, δ ∈
    TauCeti.derivationLieAlgebra K E) (hS0 : (S : Set E) ⊆ deltaNilpotentComp Δ 0)
    [OreLocalization.OreSet (submonoidInConstSubalgebra hΔ S)] (i : ℕ) : (deltaNilpotentComp Δ
    i)[(submonoidInConstSubalgebra hΔ S)⁻¹] →ₗ[K] deltaNilpotentComp (locDelta (S := S) hΔ hS0) i
    where
  toFun := OreLocalization.liftExpand
    (fun x s ↦ ⟨(x : E) /ₒ ⟨s.1.1, s.2⟩,
      oreDiv_mem_locDeltaNilpotentComp_of_mem hΔ hS0 x.2 ⟨s.1.1, s.2⟩⟩)
    fun x t s hts ↦ Subtype.ext (OreLocalization.expand (x : E) ⟨s.1.1, s.2⟩ (t : E) hts)
  map_add' x y := by
    induction x using OreLocalization.ind with | _ x₁ s₁
    induction y using OreLocalization.ind with | _ x₂ s₂
    rcases OreLocalization.oreDivAddChar' x₁ x₂ s₁ s₂ with ⟨r, s, hrs, hq⟩
    rw [hq]; apply Subtype.ext
    exact (OreLocalization.oreDiv_add_char ⟨s₁.1.1, s₁.2⟩ ⟨s₂.1.1, s₂.2⟩ (r : E) ⟨s.1.1, s.2⟩
      (congr_arg Subtype.val hrs)).symm
  map_smul' k x := by
    induction x using OreLocalization.ind with | _ m s
    rw [RingHom.id_apply, smul_oreDiv_const k m s]; apply Subtype.ext
    change ((k • m : deltaNilpotentComp Δ i) : E) /ₒ (⟨s.1.1, s.2⟩ : S) = k • ((m : E) /ₒ (⟨s.1.1,
      s.2⟩ : S) : E[S⁻¹])
    exact (smul_oreDiv_const k (m : E) (⟨s.1.1, s.2⟩ : S)).symm
private lemma locCompToTargetLinearMap_injective {Δ : Set (Module.End K E)} (hΔ : ∀ δ ∈ Δ, δ ∈
    TauCeti.derivationLieAlgebra K E) (hS0 : (S : Set E) ⊆ deltaNilpotentComp Δ 0)
    [OreLocalization.OreSet (submonoidInConstSubalgebra hΔ S)] (i : ℕ) : Function.Injective
    (locCompToTargetLinearMap (S := S) hΔ hS0 i) := by
  rw [injective_iff_map_eq_zero]; refine OreLocalization.ind fun m s h0 ↦ ?_
  obtain ⟨t, ht⟩ := OreLocalization.oreDiv_eq_zero_iff_mem_leftTorsionSet.mp (congr_arg Subtype.val
    h0)
  let t₀ : submonoidInConstSubalgebra hΔ S := ⟨⟨t.1, hS0 t.2⟩, t.2⟩
  have ht₀m : t₀ • m = 0 := Subtype.ext ht
  rw [OreLocalization.expand' m s t₀, ht₀m, OreLocalization.zero_oreDiv]
end LocalizedDerivation

/-! #### Torsion-free localization ($S \in \mathrm{Den}_l(E, 0)$) -/

section TorsionFreeLocalization
private lemma ore_mem_deltaNilpotentComp_of_bot {S : Submonoid E} {Δ : Set (Module.End K E)} (hΔ :
    ∀ δ ∈ Δ, δ ∈ TauCeti.derivationLieAlgebra K E) (hS : OreLocalization.IsLeftDenominatorSetWith S
    ⊥) (hS0 : (S : Set E) ⊆ deltaNilpotentComp Δ 0) {i : ℕ} {x e t s : E} (hx : x ∈
    deltaNilpotentComp Δ i) (ht : t ∈ S) (hs : s ∈ S) (het : t * x = e * s) : e ∈
    deltaNilpotentComp Δ i :=
  mem_deltaNilpotentComp_iff.mpr fun w hw hlen ↦ by
    have h1 : t * w.prod x = 0 := by rw [(mem_deltaNilpotentComp_iff.mp hx) w hw hlen, mul_zero]
    rw [← word_prod_mul_const_left hΔ (hS0 ht) hw x, het, word_prod_mul_const_right hΔ (hS0 hs) hw
      e] at h1
    exact (TwoSidedIdeal.mem_bot E).mp ((hS.2 _).mpr (hS.1.rightTorsionSet_subset ⟨⟨s, hs⟩, h1⟩))
private lemma comap_bot_subalgebra_val (B : Subalgebra K E) : (⊥ : TwoSidedIdeal E).comap
    B.val.toRingHom = ⊥ := by
  ext x; rw [TwoSidedIdeal.mem_comap, TwoSidedIdeal.mem_bot, TwoSidedIdeal.mem_bot]
  exact map_eq_zero_iff _ Subtype.coe_injective
/-- If $S \in \mathrm{Den}_l(E, \bot)$ and $S \subseteq N_\Delta(E)_0$, then $S \subseteq
N_\Delta(E)$ belongs to $\mathrm{Den}_l(N_\Delta(E), \bot)$. -/
theorem isLeftDenominatorSetWith_bot_deltaNilpotentSubalgebra {S : Submonoid E} {Δ : Set
    (Module.End K E)} (hΔ : ∀ δ ∈ Δ, δ ∈ TauCeti.derivationLieAlgebra K E) (hS :
    OreLocalization.IsLeftDenominatorSetWith S ⊥) (hS0 : (S : Set E) ⊆ deltaNilpotentComp Δ 0) :
    OreLocalization.IsLeftDenominatorSetWith (submonoidInDeltaNilpotent hΔ S) ⊥ := by
  rw [← comap_bot_subalgebra_val (deltaNilpotentSubalgebra hΔ)]
  refine isLeftDenominatorSetWith_subalgebra hS (fun s hs ↦ (mem_deltaNilpotentSubalgebra_iff
    hΔ).mpr ⟨0, hS0 hs⟩) ?_
  rw [OreLocalization.satisfiesLeftOre_iff]; intro n s; have hsE : (s.1 : E) ∈ S := s.2
  obtain ⟨e, t, het⟩ := (OreLocalization.satisfiesLeftOre_iff.mp hS.1.satisfiesLeftOre) (n : E)
    ⟨s.1.1, hsE⟩
  obtain ⟨i, hi⟩ := (mem_deltaNilpotentSubalgebra_iff hΔ).mp n.2
  exact ⟨⟨e, (mem_deltaNilpotentSubalgebra_iff hΔ).mpr ⟨i, ore_mem_deltaNilpotentComp_of_bot hΔ hS
    hS0 hi t.2 hsE het⟩⟩, ⟨⟨t.1, (mem_deltaNilpotentSubalgebra_iff hΔ).mpr ⟨0, hS0 t.2⟩⟩, t.2⟩,
    Subtype.ext het⟩
/-- If $S \in \mathrm{Den}_l(E, \bot)$ and $S \subseteq N_\Delta(E)_0$, then $S$ is a regular left
denominator set in $N_\Delta(E)_0$. -/
theorem isLeftDenominatorSetWith_bot_constSubalgebra {S : Submonoid E} {Δ : Set (Module.End K E)}
    (hΔ : ∀ δ ∈ Δ, δ ∈ TauCeti.derivationLieAlgebra K E) (hS :
    OreLocalization.IsLeftDenominatorSetWith S ⊥) (hS0 : (S : Set E) ⊆ deltaNilpotentComp Δ 0) :
    OreLocalization.IsLeftDenominatorSetWith (submonoidInConstSubalgebra hΔ S) ⊥ := by
  rw [← comap_bot_subalgebra_val (constSubalgebra hΔ)]
  refine isLeftDenominatorSetWith_subalgebra hS (fun s hs ↦ hS0 hs) ?_
  rw [OreLocalization.satisfiesLeftOre_iff]; intro c s; have hsE : (s.1 : E) ∈ S := s.2
  obtain ⟨e, t, het⟩ := (OreLocalization.satisfiesLeftOre_iff.mp hS.1.satisfiesLeftOre) (c : E)
    ⟨s.1.1, hsE⟩
  exact ⟨⟨e, ore_mem_deltaNilpotentComp_of_bot hΔ hS hS0 c.2 t.2 hsE het⟩, ⟨⟨t.1, hS0 t.2⟩, t.2⟩,
    Subtype.ext het⟩
variable {S : Submonoid E} [OreLocalization.OreSet S]
/-- When $S \in \mathrm{Den}_l(E, \bot)$, `numeratorAlgHom` embeds $E$ into $E[S^{-1}]$. -/
theorem numeratorAlgHom_injective_of_bot (hS : OreLocalization.IsLeftDenominatorSetWith S ⊥) :
    Function.Injective (numeratorAlgHom K S) := by
  change Function.Injective (OreLocalization.numeratorRingHom (S := S))
  rw [OreLocalization.numeratorRingHom_injective_iff]
  ext e; rw [← hS.2 e, TwoSidedIdeal.mem_bot, Set.mem_singleton_iff]
/-- Restriction of `numeratorAlgHom` embeds any subalgebra $A \subseteq E$ into $E[S^{-1}]$. -/
theorem subalgebra_embedding_injective_of_bot (A : Subalgebra K E) (hS :
    OreLocalization.IsLeftDenominatorSetWith S ⊥) : Function.Injective ((numeratorAlgHom K S).comp
    A.val) :=
  (numeratorAlgHom_injective_of_bot (K := K) hS).comp Subtype.coe_injective
/-- Characterization $e /_{\mathrm{o}} s \in N_{\tilde{\Delta}}(S^{-1} E)_i \iff e \in
N_\Delta(E)_i$ when $S \in \mathrm{Den}_l(E, \bot)$. -/
theorem oreDiv_mem_locDeltaNilpotentComp_iff_of_bot {Δ : Set (Module.End K E)} (hΔ : ∀ δ ∈ Δ, δ ∈
    TauCeti.derivationLieAlgebra K E) (hS : OreLocalization.IsLeftDenominatorSetWith S ⊥) (hS0 : (S
    : Set E) ⊆ deltaNilpotentComp Δ 0) {i : ℕ} {e : E} {s : S} : (e /ₒ s : E[S⁻¹]) ∈
    deltaNilpotentComp (locDelta (S := S) hΔ hS0) i ↔
      e ∈ deltaNilpotentComp Δ i := by
  rw [oreDiv_mem_locDeltaNilpotentComp_iff, mem_deltaNilpotentComp_iff]
  exact forall₃_congr fun w _ _ ↦ by rw [← hS.2 (w.prod e), TwoSidedIdeal.mem_bot]
/-- Canonical $K$-algebra isomorphism $S^{-1} N_\Delta(E) \simeqₐ[K] N_{\tilde{\Delta}}(S^{-1} E)$
when $S \in \mathrm{Den}_l(E, \bot)$ and $S \subseteq N_\Delta(E)_0$. -/
noncomputable def locDeltaNilpotentAlgEquivOfBot {Δ : Set (Module.End K E)} (hΔ : ∀ δ ∈ Δ, δ ∈
    TauCeti.derivationLieAlgebra K E) (hS : OreLocalization.IsLeftDenominatorSetWith S ⊥) (hS0 : (S
    : Set E) ⊆ deltaNilpotentComp Δ 0) [OreLocalization.OreSet (submonoidInDeltaNilpotent hΔ S)] :
    (deltaNilpotentSubalgebra hΔ)[(submonoidInDeltaNilpotent hΔ S)⁻¹] ≃ₐ[K]
    deltaNilpotentSubalgebra (locDelta_subset_derivationLieAlgebra (S := S) hΔ hS0) :=
  locDeltaNilpotentAlgEquivOfSurj hΔ hS0 fun y hy ↦ by
    induction y using OreLocalization.ind with | _ e s
    obtain ⟨i, hi⟩ := (mem_deltaNilpotentSubalgebra_iff _).mp hy
    exact ⟨⟨e, (mem_deltaNilpotentSubalgebra_iff hΔ).mpr ⟨i,
      (oreDiv_mem_locDeltaNilpotentComp_iff_of_bot hΔ hS hS0).mp hi⟩⟩, ⟨⟨s.1,
      (mem_deltaNilpotentSubalgebra_iff hΔ).mpr ⟨0, hS0 s.2⟩⟩, s.2⟩, rfl⟩
@[simp, grind =] theorem locDeltaNilpotentAlgEquivOfBot_oreDiv {Δ : Set (Module.End K E)} (hΔ : ∀ δ
    ∈ Δ, δ ∈ TauCeti.derivationLieAlgebra K E) (hS : OreLocalization.IsLeftDenominatorSetWith S ⊥)
    (hS0 : (S : Set E) ⊆ deltaNilpotentComp Δ 0) [OreLocalization.OreSet (submonoidInDeltaNilpotent
    hΔ S)] (n : deltaNilpotentSubalgebra hΔ) (s : submonoidInDeltaNilpotent hΔ S) :
    (locDeltaNilpotentAlgEquivOfBot hΔ hS hS0 (n /ₒ s) : E[S⁻¹]) = (n : E) /ₒ ⟨s.1.1, s.2⟩ :=
  locSubalgebraToAmbientAlgHom_oreDiv hΔ n s
/-- Canonical $K$-linear isomorphism $S^{-1} N_\Delta(E)_i \simeqₗ[K]
N_{\tilde{\Delta}}(S^{-1} E)_i$ when $S \in \mathrm{Den}_l(E, \bot)$. -/
noncomputable def locDeltaNilpotentCompLinearEquivOfBot {Δ : Set (Module.End K E)} (hΔ : ∀ δ ∈ Δ, δ
    ∈ TauCeti.derivationLieAlgebra K E) (hS : OreLocalization.IsLeftDenominatorSetWith S ⊥) (hS0 :
    (S : Set E) ⊆ deltaNilpotentComp Δ 0) [OreLocalization.OreSet (submonoidInConstSubalgebra hΔ
    S)] (i : ℕ) : (deltaNilpotentComp Δ i)[(submonoidInConstSubalgebra hΔ S)⁻¹] ≃ₗ[K]
    deltaNilpotentComp (locDelta (S := S) hΔ hS0) i :=
  LinearEquiv.ofBijective (locCompToTargetLinearMap hΔ hS0 i)
    ⟨locCompToTargetLinearMap_injective hΔ hS0 i, fun ⟨y, hy⟩ ↦ by
      induction y using OreLocalization.ind with | _ e s
      exact ⟨⟨e, (oreDiv_mem_locDeltaNilpotentComp_iff_of_bot hΔ hS hS0).mp hy⟩ /ₒ ⟨⟨s.1, hS0 s.2⟩,
        s.2⟩, Subtype.ext rfl⟩⟩
@[simp, grind =] theorem locDeltaNilpotentCompLinearEquivOfBot_oreDiv {Δ : Set (Module.End K E)}
    (hΔ : ∀ δ ∈ Δ, δ ∈ TauCeti.derivationLieAlgebra K E) (hS :
    OreLocalization.IsLeftDenominatorSetWith S ⊥) (hS0 : (S : Set E) ⊆ deltaNilpotentComp Δ 0)
    [OreLocalization.OreSet (submonoidInConstSubalgebra hΔ S)] (i : ℕ) (m : deltaNilpotentComp Δ i)
    (s : submonoidInConstSubalgebra hΔ S) : (locDeltaNilpotentCompLinearEquivOfBot hΔ hS hS0 i (m
    /ₒ s) : E[S⁻¹]) = (m : E) /ₒ ⟨s.1.1, s.2⟩ := (rfl)
end TorsionFreeLocalization

/-! #### General denominator sets ($S \in \mathrm{Den}_l(E, I)$) and quotient reduction -/

section GeneralDenominatorSet
variable {S : Submonoid E} {I : TwoSidedIdeal E}
private lemma exists_common_left_annihilator_of_finite (hore : OreLocalization.SatisfiesLeftOre S)
    {F : Set E} (hFfin : F.Finite) (hF : F ⊆ OreLocalization.leftTorsionSet S) : ∃ s : S, ∀ x ∈ F,
    (s : E) * x = 0 := by
  classical
  suffices ∀ G : Finset E, (G : Set E) ⊆ OreLocalization.leftTorsionSet S →
      ∃ s : S, ∀ x ∈ (G : Set E), (s : E) * x = 0 by
    obtain ⟨G, rfl⟩ := hFfin.exists_finset_coe; exact this G hF
  intro G; induction G using Finset.induction_on with
  | empty => intro _; exact ⟨1, by simp⟩
  | insert a G _ ih =>
    intro hFG; obtain ⟨s₁, hs₁⟩ := hFG (Finset.mem_coe.mpr (Finset.mem_insert_self a G))
    obtain ⟨s₂, hs₂⟩ := ih (fun x hx ↦ hFG (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx)))
    obtain ⟨r', s', heq⟩ := (OreLocalization.satisfiesLeftOre_iff.mp hore) (s₁ : E) s₂
    refine ⟨s' * s₁, fun x hx ↦ ?_⟩; rcases Finset.mem_insert.mp hx with rfl | hxG
    · rw [Submonoid.coe_mul, mul_assoc, hs₁, mul_zero]
    · rw [Submonoid.coe_mul, heq, mul_assoc, hs₂ x hxG, mul_zero]
private lemma finite_words_of_finite {α : Type*} {Δ : Set α} (hfin : Δ.Finite) (m : ℕ) : {w : List
    α | (∀ x ∈ w, x ∈ Δ) ∧ w.length = m}.Finite := by
  induction m with
  | zero =>
    exact Set.Finite.subset (Set.finite_singleton []) fun w ⟨_, hlen⟩ ↦ Set.mem_singleton_iff.mpr
      (List.length_eq_zero_iff.mp hlen)
  | succ m ih =>
    refine Set.Finite.subset ((hfin.prod ih).image fun p : α × List α ↦ p.1 :: p.2) ?_
    rintro w ⟨hw, hlen⟩; cases w with
    | nil => simp at hlen
    | cons a l =>
      exact ⟨(a, l), ⟨hw a List.mem_cons_self, fun x hx ↦ hw x (List.mem_cons_of_mem a hx), by
        simpa using hlen⟩, rfl⟩
private lemma exists_mul_mem_deltaNilpotentComp_of_word_torsion {Δ : Set (Module.End K E)} (hΔ : ∀
    δ ∈ Δ, δ ∈ TauCeti.derivationLieAlgebra K E) (hore : OreLocalization.SatisfiesLeftOre S) (hS0 :
    (S : Set E) ⊆ deltaNilpotentComp Δ 0) (hfin : Δ.Finite) {i : ℕ} {e : E} (htor : ∀ w : List
    (Module.End K E), (∀ δ ∈ w, δ ∈ Δ) → w.length = i + 1 → w.prod e ∈
    OreLocalization.leftTorsionSet S) : ∃ s' : S, (s' : E) * e ∈ deltaNilpotentComp Δ i := by
  obtain ⟨s', hs'⟩ := exists_common_left_annihilator_of_finite hore ((finite_words_of_finite hfin
    (i + 1)).image fun w ↦ w.prod e) (by rintro _ ⟨w, ⟨hw, hlen⟩, rfl⟩; exact htor w hw hlen)
  refine ⟨s', mem_deltaNilpotentComp_iff.mpr fun w hw hlen ↦ ?_⟩
  rw [word_prod_mul_const_left hΔ (hS0 s'.2) hw e]; exact hs' (w.prod e) ⟨w, ⟨hw, hlen⟩, rfl⟩
private lemma exists_ore_mem_deltaNilpotentComp_of_finite {Δ : Set (Module.End K E)} (hΔ : ∀ δ ∈ Δ,
    δ ∈ TauCeti.derivationLieAlgebra K E) (hS : OreLocalization.IsLeftDenominatorSetWith S I) (hS0
    : (S : Set E) ⊆ deltaNilpotentComp Δ 0) (hfin : Δ.Finite) {i : ℕ} {x s : E} (hx : x ∈
    deltaNilpotentComp Δ i) (hs : s ∈ S) : ∃ (e' : E) (t' : S), e' ∈ deltaNilpotentComp Δ i ∧ (t' :
    E) * x = e' * s := by
  obtain ⟨e, t, het⟩ := (OreLocalization.satisfiesLeftOre_iff.mp hS.1.satisfiesLeftOre) x ⟨s, hs⟩
  change (t : E) * x = e * s at het
  obtain ⟨s', hs'e⟩ := exists_mul_mem_deltaNilpotentComp_of_word_torsion hΔ hS.1.satisfiesLeftOre
    hS0 hfin (i := i) (e := e) fun w hw hlen ↦ by
      have h1 : (t : E) * w.prod x = 0 := by
        rw [(mem_deltaNilpotentComp_iff.mp hx) w hw hlen, mul_zero]
      rw [← word_prod_mul_const_left hΔ (hS0 t.2) hw x, het, word_prod_mul_const_right hΔ (hS0 hs)
        hw e] at h1
      exact hS.1.rightTorsionSet_subset ⟨⟨s, hs⟩, h1⟩
  exact ⟨(s' : E) * e, s' * t, hs'e, by rw [Submonoid.coe_mul, mul_assoc, het, ← mul_assoc]⟩
/-- For $S \in \mathrm{Den}_l(E, I)$ with $S \subseteq N_\Delta(E)_0$, $\delta(I) \subseteq I$ for
all $\delta \in \Delta$. -/
theorem delta_mapsTo_assocIdeal {Δ : Set (Module.End K E)} (hΔ : ∀ δ ∈ Δ, δ ∈
    TauCeti.derivationLieAlgebra K E) (hS : OreLocalization.IsLeftDenominatorSetWith S I) (hS0 : (S
    : Set E) ⊆ deltaNilpotentComp Δ 0) {δ : Module.End K E} (hδ : δ ∈ Δ) {a : E} (ha : a ∈ I) : δ a
    ∈ I := by
  obtain ⟨s, hsa⟩ := (hS.2 a).mp ha; refine (hS.2 (δ a)).mpr ⟨s, ?_⟩
  rw [← derivation_mul_const_left (hΔ δ hδ) (mem_deltaNilpotentComp_zero_iff.mp (hS0 s.2) δ hδ) a,
    hsa, map_zero]
/-- If $S \in \mathrm{Den}_l(E, I)$, $S \subseteq N_\Delta(E)_0$, and $\Delta$ is finite, then
$S \subseteq N_\Delta(E)$ belongs to $\mathrm{Den}_l(N_\Delta(E), N_\Delta(E) \cap I)$. -/
theorem isLeftDenominatorSetWith_deltaNilpotentSubalgebra_of_finite {Δ : Set (Module.End K E)} (hΔ
    : ∀ δ ∈ Δ, δ ∈ TauCeti.derivationLieAlgebra K E) (hS : OreLocalization.IsLeftDenominatorSetWith
    S I) (hS0 : (S : Set E) ⊆ deltaNilpotentComp Δ 0) (hfin : Δ.Finite) :
    OreLocalization.IsLeftDenominatorSetWith (submonoidInDeltaNilpotent hΔ S) (I.comap
    (deltaNilpotentSubalgebra hΔ).val.toRingHom) := by
  refine isLeftDenominatorSetWith_subalgebra hS (fun s hs ↦ (mem_deltaNilpotentSubalgebra_iff
    hΔ).mpr ⟨0, hS0 hs⟩) ?_
  rw [OreLocalization.satisfiesLeftOre_iff]; intro n s
  obtain ⟨i, hi⟩ := (mem_deltaNilpotentSubalgebra_iff hΔ).mp n.2
  obtain ⟨e', t', he', hrel⟩ := exists_ore_mem_deltaNilpotentComp_of_finite hΔ hS hS0 hfin hi (s.2
    : (s.1 : E) ∈ S)
  exact ⟨⟨e', (mem_deltaNilpotentSubalgebra_iff hΔ).mpr ⟨i, he'⟩⟩, ⟨⟨t'.1,
    (mem_deltaNilpotentSubalgebra_iff hΔ).mpr ⟨0, hS0 t'.2⟩⟩, t'.2⟩, Subtype.ext hrel⟩
/-- If $S \in \mathrm{Den}_l(E, I)$, $S \subseteq N_\Delta(E)_0$, and $\Delta$ is finite, then
$S \subseteq N_\Delta(E)_0$ belongs to $\mathrm{Den}_l(N_\Delta(E)_0, N_\Delta(E)_0 \cap I)$. -/
theorem isLeftDenominatorSetWith_constSubalgebra_of_finite {Δ : Set (Module.End K E)} (hΔ : ∀ δ ∈
    Δ, δ ∈ TauCeti.derivationLieAlgebra K E) (hS : OreLocalization.IsLeftDenominatorSetWith S I)
    (hS0 : (S : Set E) ⊆ deltaNilpotentComp Δ 0) (hfin : Δ.Finite) :
    OreLocalization.IsLeftDenominatorSetWith (submonoidInConstSubalgebra hΔ S) (I.comap
    (constSubalgebra hΔ).val.toRingHom) := by
  refine isLeftDenominatorSetWith_subalgebra hS (fun s hs ↦ hS0 hs) ?_
  rw [OreLocalization.satisfiesLeftOre_iff]; intro c s
  obtain ⟨e', t', he', hrel⟩ := exists_ore_mem_deltaNilpotentComp_of_finite hΔ hS hS0 hfin c.2 (s.2
    : (s.1 : E) ∈ S)
  exact ⟨⟨e', he'⟩, ⟨⟨t'.1, hS0 t'.2⟩, t'.2⟩, Subtype.ext hrel⟩
/-- Fraction characterization of $N_{\tilde{\Delta}}(S^{-1} E)_i$ when $\Delta$ is finite. -/
theorem mem_locDeltaNilpotentComp_iff_exists_oreDiv_of_finite [OreLocalization.OreSet S] {Δ : Set
    (Module.End K E)} (hΔ : ∀ δ ∈ Δ, δ ∈ TauCeti.derivationLieAlgebra K E) (hS :
    OreLocalization.IsLeftDenominatorSetWith S I) (hS0 : (S : Set E) ⊆ deltaNilpotentComp Δ 0)
    (hfin : Δ.Finite) {i : ℕ} {x : E[S⁻¹]} : x ∈ deltaNilpotentComp (locDelta (S := S) hΔ hS0) i ↔
      ∃ (n : E) (s : S), n ∈ deltaNilpotentComp Δ i ∧ x = n /ₒ s := by
  refine ⟨fun hx ↦ ?_, fun ⟨n, s, hn, hxn⟩ ↦ hxn ▸ oreDiv_mem_locDeltaNilpotentComp_of_mem hΔ hS0
    hn s⟩
  induction x using OreLocalization.ind with | _ e t
  obtain ⟨t₁, ht₁e⟩ := exists_mul_mem_deltaNilpotentComp_of_word_torsion hΔ hS.1.satisfiesLeftOre
    hS0 hfin ((oreDiv_mem_locDeltaNilpotentComp_iff hΔ hS0).mp hx)
  exact ⟨(t₁ : E) * e, t₁ * t, ht₁e, OreLocalization.expand' e t t₁⟩
/-- Canonical $K$-algebra isomorphism $S^{-1} N_\Delta(E) \simeqₐ[K] N_{\tilde{\Delta}}(S^{-1} E)$
when $S \in \mathrm{Den}_l(E, I)$, $S \subseteq N_\Delta(E)_0$, and $\Delta$ is finite. -/
noncomputable def locDeltaNilpotentAlgEquivOfFinite [OreLocalization.OreSet S] {Δ : Set (Module.End
    K E)} (hΔ : ∀ δ ∈ Δ, δ ∈ TauCeti.derivationLieAlgebra K E) (hS :
    OreLocalization.IsLeftDenominatorSetWith S I) (hS0 : (S : Set E) ⊆ deltaNilpotentComp Δ 0)
    (hfin : Δ.Finite) [OreLocalization.OreSet (submonoidInDeltaNilpotent hΔ S)] :
    (deltaNilpotentSubalgebra hΔ)[(submonoidInDeltaNilpotent hΔ S)⁻¹] ≃ₐ[K]
    deltaNilpotentSubalgebra (locDelta_subset_derivationLieAlgebra (S := S) hΔ hS0) :=
  locDeltaNilpotentAlgEquivOfSurj hΔ hS0 fun y hy ↦ by
    obtain ⟨i, hi⟩ := (mem_deltaNilpotentSubalgebra_iff _).mp hy
    obtain ⟨n, s, hn, rfl⟩ := (mem_locDeltaNilpotentComp_iff_exists_oreDiv_of_finite hΔ hS hS0
      hfin).mp hi
    exact ⟨⟨n, (mem_deltaNilpotentSubalgebra_iff hΔ).mpr ⟨i, hn⟩⟩, ⟨⟨s.1,
      (mem_deltaNilpotentSubalgebra_iff hΔ).mpr ⟨0, hS0 s.2⟩⟩, s.2⟩, rfl⟩
/-- Canonical $K$-linear isomorphism $S^{-1} N_\Delta(E)_i \simeqₗ[K]
N_{\tilde{\Delta}}(S^{-1} E)_i$ when $S \in \mathrm{Den}_l(E, I)$ and $\Delta$ is finite. -/
noncomputable def locDeltaNilpotentCompLinearEquivOfFinite [OreLocalization.OreSet S] {Δ : Set
    (Module.End K E)} (hΔ : ∀ δ ∈ Δ, δ ∈ TauCeti.derivationLieAlgebra K E) (hS :
    OreLocalization.IsLeftDenominatorSetWith S I) (hS0 : (S : Set E) ⊆ deltaNilpotentComp Δ 0)
    (hfin : Δ.Finite) [OreLocalization.OreSet (submonoidInConstSubalgebra hΔ S)] (i : ℕ) :
    (deltaNilpotentComp Δ i)[(submonoidInConstSubalgebra hΔ S)⁻¹] ≃ₗ[K] deltaNilpotentComp
    (locDelta (S := S) hΔ hS0) i :=
  LinearEquiv.ofBijective (locCompToTargetLinearMap hΔ hS0 i)
    ⟨locCompToTargetLinearMap_injective hΔ hS0 i, fun ⟨y, hy⟩ ↦ by
      obtain ⟨n, s, hn, rfl⟩ := (mem_locDeltaNilpotentComp_iff_exists_oreDiv_of_finite hΔ hS hS0
        hfin).mp hy
      exact ⟨⟨n, hn⟩ /ₒ ⟨⟨s.1, hS0 s.2⟩, s.2⟩, Subtype.ext rfl⟩⟩

/-! #### Quotient reduction $\overline{E} = E \mathbin{\!/\!} I$ -/

/-- Descent $\bar{\delta} \in \mathrm{End}_K(E / I)$ of an $I$-stable $K$-derivation. -/
def quotDerivation (δ : Module.End K E) (hstab : ∀ x ∈ I, δ x ∈ I) : Module.End K (E ⧸ I) :=
  Submodule.mapQ (I.asIdeal.restrictScalars K) (I.asIdeal.restrictScalars K) δ
    (fun x hx ↦ hstab x hx)
@[simp, grind =] theorem quotDerivation_mk (δ : Module.End K E) (hstab : ∀ x ∈ I, δ x ∈ I) (e : E)
    : quotDerivation (I := I) δ hstab (TwoSidedIdeal.Quotient.mk I e) =
      TwoSidedIdeal.Quotient.mk I (δ e) := by
  rw [← TwoSidedIdeal.Quotient.idealQuotientMk_asIdeal_eq_mk, ←
    TwoSidedIdeal.Quotient.idealQuotientMk_asIdeal_eq_mk]; exact Submodule.mapQ_apply _ _ _ e
/-- `quotDerivation` is a $K$-derivation of $E \mathbin{\!/\!} I$. -/
theorem quotDerivation_mem_derivationLieAlgebra {δ : Module.End K E} (hδ : δ ∈
    TauCeti.derivationLieAlgebra K E) (hstab : ∀ x ∈ I, δ x ∈ I) : quotDerivation (I := I) δ hstab
    ∈ TauCeti.derivationLieAlgebra K (E ⧸ I) := by
  rw [TauCeti.mem_derivationLieAlgebra]
  refine TwoSidedIdeal.Quotient.forall.mpr fun x ↦ TwoSidedIdeal.Quotient.forall.mpr fun y ↦ ?_
  rw [← map_mul (TwoSidedIdeal.Quotient.mk I) x y, quotDerivation_mk,
    TauCeti.mem_derivationLieAlgebra.mp hδ x y, map_add, map_mul, map_mul, quotDerivation_mk,
    quotDerivation_mk]
/-- Descent of an $I$-stable $A$-derivation to an $A.\mathrm{map}(\pi)$-derivation of $E / I$. -/
theorem isSubalgebraDerivation_quotDerivation {A : Subalgebra K E} {δ : Module.End K E} (hδ :
    IsSubalgebraDerivation A δ) (hstab : ∀ x ∈ I, δ x ∈ I) : IsSubalgebraDerivation (A.map
    (quotMkAlgHom K I)) (quotDerivation (I := I) δ hstab) := by
  refine ⟨quotDerivation_mem_derivationLieAlgebra hδ.derivation hstab, fun _ ⟨a, ha, h⟩ ↦ ?_⟩
  rw [← h]; change quotDerivation (I := I) δ hstab (quotMkAlgHom K I a) = 0
  rw [quotMkAlgHom_apply, quotDerivation_mk, hδ.map_mem_eq_zero ha, map_zero]
/-- Descended derivation family $\overline{\Delta} \subseteq \mathrm{End}_K(E / I)$. -/
@[expose] def quotDelta {Δ : Set (Module.End K E)} (hΔ : ∀ δ ∈ Δ, δ ∈ TauCeti.derivationLieAlgebra
    K E) (hS : OreLocalization.IsLeftDenominatorSetWith S I) (hS0 : (S : Set E) ⊆
    deltaNilpotentComp Δ 0) : Set (Module.End K (E ⧸ I)) :=
  Set.range fun d : Δ ↦ quotDerivation (I := I) d.1
    (fun _ hx ↦ delta_mapsTo_assocIdeal hΔ hS hS0 d.2 hx)
/-- Every element of `quotDelta` is a $K$-derivation of $E \mathbin{\!/\!} I$. -/
theorem quotDelta_subset_derivationLieAlgebra {Δ : Set (Module.End K E)} (hΔ : ∀ δ ∈ Δ, δ ∈
    TauCeti.derivationLieAlgebra K E) (hS : OreLocalization.IsLeftDenominatorSetWith S I) (hS0 : (S
    : Set E) ⊆ deltaNilpotentComp Δ 0) : ∀ D ∈ quotDelta hΔ hS hS0, D ∈
    TauCeti.derivationLieAlgebra K (E ⧸ I) := by
  rintro _ ⟨d, rfl⟩; exact quotDerivation_mem_derivationLieAlgebra (hΔ d.1 d.2) _
/-- Every element of `quotDelta` is an $A.\mathrm{map}(\pi)$-derivation of $E \mathbin{\!/\!} I$. -/
theorem isSubalgebraDerivation_of_mem_quotDelta {A : Subalgebra K E} {Δ : Set (Module.End K E)} (hΔ
    : ∀ δ ∈ Δ, IsSubalgebraDerivation A δ) (hS : OreLocalization.IsLeftDenominatorSetWith S I) (hS0
    : (S : Set E) ⊆ deltaNilpotentComp Δ 0) : ∀ D ∈ quotDelta (fun δ hδ ↦ (hΔ δ hδ).derivation) hS
    hS0, IsSubalgebraDerivation (A.map (quotMkAlgHom K I)) D := by
  rintro _ ⟨d, rfl⟩; exact isSubalgebraDerivation_quotDerivation (hΔ d.1 d.2) _
/-- Image submonoid $\overline{S} = \{s + I \mid s \in S\} \subseteq E / I$. -/
@[expose] def quotSubmonoid (S : Submonoid E) (I : TwoSidedIdeal E) : Submonoid (E ⧸ I) :=
  S.map (TwoSidedIdeal.Quotient.mkRingHom I)
@[simp, grind =] lemma mem_quotSubmonoid_iff {q : E ⧸ I} : q ∈ quotSubmonoid S I ↔ ∃ s ∈ S,
    TwoSidedIdeal.Quotient.mk I s = q := by
  simp [quotSubmonoid, TwoSidedIdeal.Quotient.coe_mkRingHom]
private def toQuotSubmonoid (I : TwoSidedIdeal E) (s : S) : quotSubmonoid S I :=
  ⟨TwoSidedIdeal.Quotient.mk I s.1, mem_quotSubmonoid_iff.mpr ⟨s.1, s.2, rfl⟩⟩
/-- For $S \in \mathrm{Den}_l(E, I)$, $\overline{S}$ lies in $\mathrm{Den}_l(E / I, \bot)$. -/
theorem isLeftDenominatorSetWith_bot_quotSubmonoid (hS : OreLocalization.IsLeftDenominatorSetWith S
    I) : OreLocalization.IsLeftDenominatorSetWith (quotSubmonoid S I) ⊥ := by
  let Sbar := quotSubmonoid S I
  have hmul0 : OreLocalization.IsMultiplicativeSet Sbar := by
    rintro ⟨s, hsS, hs0⟩
    rw [TwoSidedIdeal.Quotient.coe_mkRingHom, TwoSidedIdeal.Quotient.eq_zero_iff_mem, hS.2 s] at hs0
    obtain ⟨t, hts⟩ := hs0; exact hS.1.zero_notMem (hts ▸ S.mul_mem t.2 hsS)
  have hore : OreLocalization.SatisfiesLeftOre Sbar := by
    rw [OreLocalization.satisfiesLeftOre_iff]; rintro q ⟨_, ⟨s, hsS, rfl⟩⟩
    obtain ⟨e, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective I q
    obtain ⟨e', s', heq⟩ := (OreLocalization.satisfiesLeftOre_iff.mp hS.1.satisfiesLeftOre) e ⟨s,
      hsS⟩
    refine ⟨TwoSidedIdeal.Quotient.mk I e', toQuotSubmonoid I s', ?_⟩
    change TwoSidedIdeal.Quotient.mk I s'.1 * TwoSidedIdeal.Quotient.mk I e =
      TwoSidedIdeal.Quotient.mk I e' * TwoSidedIdeal.Quotient.mkRingHom I s
    rw [TwoSidedIdeal.Quotient.coe_mkRingHom, ← map_mul, ← map_mul, heq]
  have hltor : ∀ q : E ⧸ I, q ∈ OreLocalization.leftTorsionSet Sbar ↔ q = 0 := by
    intro q; obtain ⟨e, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective I q
    refine ⟨fun ⟨⟨_, ⟨s, hsS, rfl⟩⟩, h0⟩ ↦ ?_, fun h0 ↦ ⟨1, by simp [h0]⟩⟩
    change TwoSidedIdeal.Quotient.mkRingHom I s * TwoSidedIdeal.Quotient.mk I e = 0 at h0
    rw [TwoSidedIdeal.Quotient.coe_mkRingHom, ← map_mul, TwoSidedIdeal.Quotient.eq_zero_iff_mem,
      hS.2 (s * e)] at h0
    obtain ⟨t, ht⟩ := h0; exact TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr ((hS.2 e).mpr ⟨t * ⟨s,
      hsS⟩, by rwa [Submonoid.coe_mul, mul_assoc]⟩)
  have hrev : OreLocalization.rightTorsionSet Sbar ⊆ OreLocalization.leftTorsionSet Sbar := by
    rintro q ⟨⟨_, ⟨s, hsS, rfl⟩⟩, hq⟩; obtain ⟨e, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective I q
    change TwoSidedIdeal.Quotient.mk I e * TwoSidedIdeal.Quotient.mkRingHom I s = 0 at hq
    rw [TwoSidedIdeal.Quotient.coe_mkRingHom, ← map_mul, TwoSidedIdeal.Quotient.eq_zero_iff_mem,
      hS.2 (e * s)] at hq; obtain ⟨t, ht⟩ := hq
    obtain ⟨u, hu⟩ := hS.1.rightTorsionSet_subset ⟨⟨s, hsS⟩, by rw [mul_assoc, ht]⟩
    exact (hltor _).mpr (TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr ((hS.2 e).mpr ⟨u * t, by rw
      [Submonoid.coe_mul, mul_assoc, hu]⟩))
  exact ⟨⟨hmul0, hore, hrev⟩, fun q ↦ by rw [TwoSidedIdeal.mem_bot, hltor]⟩
/-- For $S \subseteq N_\Delta(E)_0$, $\overline{S} \subseteq
N_{\overline{\Delta}}(\overline{E})_0$. -/
theorem quotSubmonoid_subset_deltaNilpotentComp_zero {Δ : Set (Module.End K E)} (hΔ : ∀ δ ∈ Δ, δ ∈
    TauCeti.derivationLieAlgebra K E) (hS : OreLocalization.IsLeftDenominatorSetWith S I) (hS0 : (S
    : Set E) ⊆ deltaNilpotentComp Δ 0) : (quotSubmonoid S I : Set (E ⧸ I)) ⊆ deltaNilpotentComp
    (quotDelta hΔ hS hS0) 0 := by
  intro q hq; obtain ⟨s, hsS, rfl⟩ := mem_quotSubmonoid_iff.mp hq
  refine SetLike.mem_coe.mpr (mem_deltaNilpotentComp_zero_iff.mpr ?_); rintro _ ⟨d, rfl⟩
  rw [quotDerivation_mk, (mem_deltaNilpotentComp_zero_iff.mp (hS0 hsS)) d.1 d.2, map_zero]
private noncomputable def ambientToQuotOreAlgHom [OreLocalization.OreSet S] [OreLocalization.OreSet
    (quotSubmonoid S I)] : E[S⁻¹] →ₐ[K] (E ⧸ I)[(quotSubmonoid S I)⁻¹] :=
  let Sbar := quotSubmonoid S I
  let g : E →+* (E ⧸ I)[Sbar⁻¹] :=
    (OreLocalization.numeratorRingHom (S := Sbar)).comp (TwoSidedIdeal.Quotient.mkRingHom I)
  let gS : S →* ((E ⧸ I)[Sbar⁻¹])ˣ :=
    { toFun := fun s ↦ OreLocalization.numeratorUnit (S := Sbar) (toQuotSubmonoid I s)
      map_one' := Units.ext <| by
        change (TwoSidedIdeal.Quotient.mk I (1 : E)) /ₒ (1 : Sbar) = 1
        rw [TwoSidedIdeal.Quotient.mk_one, OreLocalization.one_def]
      map_mul' := fun s₁ s₂ ↦ Units.ext <| by
        change (TwoSidedIdeal.Quotient.mk I (s₁.1 * s₂.1)) /ₒ (1 : Sbar) =
          (TwoSidedIdeal.Quotient.mk I s₁.1 /ₒ 1) * (TwoSidedIdeal.Quotient.mk I s₂.1 /ₒ 1)
        rw [map_mul, OreLocalization.mul_div_one] }
  have hgS : ∀ s : S, g s.1 = gS s := fun s ↦ by
    change (TwoSidedIdeal.Quotient.mkRingHom I s.1) /ₒ (1 : Sbar) = (TwoSidedIdeal.Quotient.mk I
      s.1) /ₒ 1; rw [TwoSidedIdeal.Quotient.coe_mkRingHom]
  { OreLocalization.universalHom g gS hgS with
    commutes' := fun k ↦ by
      have hc := OreLocalization.universalHom_commutes g gS hgS (r := algebraMap K E k)
      change OreLocalization.universalHom g gS hgS (OreLocalization.numeratorHom (algebraMap K E
        k)) = (algebraMap K (E ⧸ I) k) /ₒ (1 : Sbar)
      rw [hc]; change (TwoSidedIdeal.Quotient.mkRingHom I (algebraMap K E k)) /ₒ (1 : Sbar) = _
      rw [TwoSidedIdeal.Quotient.coe_mkRingHom, ← quotMkAlgHom_apply K I, AlgHom.commutes] }
private lemma ambientToQuotOreAlgHom_oreDiv [OreLocalization.OreSet S] [OreLocalization.OreSet
    (quotSubmonoid S I)] (e : E) (s : S) : ambientToQuotOreAlgHom (K := K) (I := I) (e /ₒ s) =
      (TwoSidedIdeal.Quotient.mk I e) /ₒ toQuotSubmonoid I s := by
  change (((1 : E ⧸ I) /ₒ toQuotSubmonoid I s) * ((TwoSidedIdeal.Quotient.mkRingHom I e) /ₒ (1 :
    quotSubmonoid S I))) = _
  rw [TwoSidedIdeal.Quotient.coe_mkRingHom, OreLocalization.mul_div_one, one_mul]
/-- Canonical $K$-algebra isomorphism $\overline{S}^{-1} \overline{E} \simeqₐ[K] S^{-1} E$. -/
noncomputable def quotOreLocalizationAlgEquiv [OreLocalization.OreSet S] [OreLocalization.OreSet
    (quotSubmonoid S I)] (hS : OreLocalization.IsLeftDenominatorSetWith S I) : (E ⧸
    I)[(quotSubmonoid S I)⁻¹] ≃ₐ[K] E[S⁻¹] :=
  (AlgEquiv.ofBijective (ambientToQuotOreAlgHom (K := K) (I := I))
    ⟨by
      rw [injective_iff_map_eq_zero]; refine OreLocalization.ind fun e s h0 ↦ ?_
      rw [ambientToQuotOreAlgHom_oreDiv, OreLocalization.oreDiv_eq_zero_iff_mem_leftTorsionSet, ←
        (isLeftDenominatorSetWith_bot_quotSubmonoid hS).2, TwoSidedIdeal.mem_bot,
        TwoSidedIdeal.Quotient.eq_zero_iff_mem, hS.2 e] at h0
      exact OreLocalization.oreDiv_eq_zero_iff_mem_leftTorsionSet.mpr h0,
     OreLocalization.ind fun q sbar ↦ by
      obtain ⟨e, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective I q
      obtain ⟨s, hsS, hs_eq⟩ := mem_quotSubmonoid_iff.mp sbar.2
      exact ⟨e /ₒ ⟨s, hsS⟩, (ambientToQuotOreAlgHom_oreDiv (K := K) e ⟨s, hsS⟩).trans (congr_arg _
        (Subtype.ext hs_eq))⟩⟩).symm
@[simp, grind =] theorem quotOreLocalizationAlgEquiv_symm_oreDiv [OreLocalization.OreSet S]
    [OreLocalization.OreSet (quotSubmonoid S I)] (hS : OreLocalization.IsLeftDenominatorSetWith S
    I) (e : E) (s : S) : (quotOreLocalizationAlgEquiv (K := K) hS).symm (e /ₒ s) =
      (TwoSidedIdeal.Quotient.mk I e) /ₒ
        ⟨TwoSidedIdeal.Quotient.mk I s.1, mem_quotSubmonoid_iff.mpr ⟨s.1, s.2, rfl⟩⟩ :=
  ambientToQuotOreAlgHom_oreDiv (K := K) e s
/-- `quotOreLocalizationAlgEquiv` intertwines localized descended derivations on
$\overline{S}^{-1} \overline{E}$ with localized derivations on $S^{-1} E$. -/
theorem quotOreLocalizationAlgEquiv_intertwines_locDerivation [OreLocalization.OreSet S]
    [OreLocalization.OreSet (quotSubmonoid S I)] {Δ : Set (Module.End K E)} (hΔ : ∀ δ ∈ Δ, δ ∈
    TauCeti.derivationLieAlgebra K E) (hS : OreLocalization.IsLeftDenominatorSetWith S I) (hS0 : (S
    : Set E) ⊆ deltaNilpotentComp Δ 0) (d : Δ) (q : (E ⧸ I)[(quotSubmonoid S I)⁻¹]) :
    let hbar := quotDelta_subset_derivationLieAlgebra hΔ hS hS0
    let hSbar0 := quotSubmonoid_subset_deltaNilpotentComp_zero hΔ hS hS0
    let dbar : quotDelta hΔ hS hS0 :=
      ⟨quotDerivation (I := I) d.1 (fun _ hx ↦ delta_mapsTo_assocIdeal hΔ hS hS0 d.2 hx), ⟨d, rfl⟩⟩
    quotOreLocalizationAlgEquiv (K := K) hS
      (locDerivation (S := quotSubmonoid S I) (hbar dbar.1 dbar.2)
        (fun _ ht ↦ mem_deltaNilpotentComp_zero_iff.mp (hSbar0 ht) dbar.1 dbar.2) q) =
      locDerivation (S := S) (hΔ d.1 d.2)
        (fun _ hs ↦ mem_deltaNilpotentComp_zero_iff.mp (hS0 hs) d.1 d.2)
        (quotOreLocalizationAlgEquiv (K := K) hS q) := by
  intro hbar hSbar0 dbar; let Φ := quotOreLocalizationAlgEquiv (K := K) hS
  let Dbar := locDerivation (S := quotSubmonoid S I) (hbar dbar.1 dbar.2)
    (fun _ ht ↦ mem_deltaNilpotentComp_zero_iff.mp (hSbar0 ht) dbar.1 dbar.2)
  let Dconj : Module.End K E[S⁻¹] := Φ.toLinearEquiv.conj Dbar
  have hDconj_der : Dconj ∈ TauCeti.derivationLieAlgebra K E[S⁻¹] :=
    (TauCeti.lieConj_mem_derivationLieAlgebra_iff (fun x y ↦ map_mul Φ x y)).mpr
    (locDerivation_mem_derivationLieAlgebra _ _)
  have h1sub : (⟨TwoSidedIdeal.Quotient.mk I ((1 : S) : E), mem_quotSubmonoid_iff.mpr ⟨1,
    S.one_mem, rfl⟩⟩ : quotSubmonoid S I) = 1 := Subtype.ext (TwoSidedIdeal.Quotient.mk_one I)
  have hDconj_eq : Dconj = locDerivation (S := S) (hΔ d.1 d.2)
      (fun _ hs ↦ mem_deltaNilpotentComp_zero_iff.mp (hS0 hs) d.1 d.2) := by
    refine locDerivation_unique (hΔ d.1 d.2) _ hDconj_der fun e ↦ ?_
    change Φ (Dbar (Φ.symm (e /ₒ (1 : S)))) = (d.1 e /ₒ (1 : S))
    rw [quotOreLocalizationAlgEquiv_symm_oreDiv, h1sub]
    change Φ (Dbar (numeratorAlgHom K (quotSubmonoid S I) (TwoSidedIdeal.Quotient.mk I e))) = _
    rw [locDerivation_numeratorAlgHom]
    have hdbar : dbar.1 (TwoSidedIdeal.Quotient.mk I e) = TwoSidedIdeal.Quotient.mk I (d.1 e) :=
      quotDerivation_mk d.1 (fun _ hx ↦ delta_mapsTo_assocIdeal hΔ hS hS0 d.2 hx) e
    rw [hdbar]; apply Φ.symm.injective
    rw [AlgEquiv.symm_apply_apply, quotOreLocalizationAlgEquiv_symm_oreDiv, h1sub]; rfl
  simpa [Dconj, LinearEquiv.conj_apply_apply] using LinearMap.congr_fun hDconj_eq (Φ q)
lemma quotSubDer {Δ : Set (Module.End K E)} (hΔ : ∀ δ ∈ Δ, δ ∈ TauCeti.derivationLieAlgebra K E)
    (hS : OreLocalization.IsLeftDenominatorSetWith S I) (hS0 : (S : Set E) ⊆ deltaNilpotentComp Δ
    0) : ∀ D ∈ quotDelta hΔ hS hS0, D ∈ TauCeti.derivationLieAlgebra K (E ⧸ I) :=
  quotDelta_subset_derivationLieAlgebra hΔ hS hS0
lemma quotLocDelta_der [OreLocalization.OreSet (quotSubmonoid S I)] {Δ : Set (Module.End K E)} (hΔ
    : ∀ δ ∈ Δ, δ ∈ TauCeti.derivationLieAlgebra K E) (hS : OreLocalization.IsLeftDenominatorSetWith
    S I) (hS0 : (S : Set E) ⊆ deltaNilpotentComp Δ 0) : ∀ D ∈ locDelta (S := quotSubmonoid S I)
    (quotSubDer hΔ hS hS0)
      (quotSubmonoid_subset_deltaNilpotentComp_zero hΔ hS hS0),
      D ∈ TauCeti.derivationLieAlgebra K ((E ⧸ I)[(quotSubmonoid S I)⁻¹]) :=
  locDelta_subset_derivationLieAlgebra (S := quotSubmonoid S I) (quotSubDer hΔ hS hS0)
    (quotSubmonoid_subset_deltaNilpotentComp_zero hΔ hS hS0)
private lemma map_quotOreLocalization_locDeltaNilpotentComp [OreLocalization.OreSet S]
    [OreLocalization.OreSet (quotSubmonoid S I)] {Δ : Set (Module.End K E)} (hΔ : ∀ δ ∈ Δ, δ ∈
    TauCeti.derivationLieAlgebra K E) (hS : OreLocalization.IsLeftDenominatorSetWith S I) (hS0 : (S
    : Set E) ⊆ deltaNilpotentComp Δ 0) (i : ℕ) (q : (E ⧸ I)[(quotSubmonoid S I)⁻¹]) :
    quotOreLocalizationAlgEquiv (K := K) hS q ∈
        deltaNilpotentComp (locDelta (S := S) hΔ hS0) i ↔
      q ∈ deltaNilpotentComp (locDelta (S := quotSubmonoid S I)
        (quotSubDer hΔ hS hS0)
        (quotSubmonoid_subset_deltaNilpotentComp_zero hΔ hS hS0)) i := by
  let Φ := quotOreLocalizationAlgEquiv (K := K) hS
  induction i generalizing q with
  | zero =>
    rw [mem_deltaNilpotentComp_zero_iff, mem_deltaNilpotentComp_zero_iff]
    refine ⟨fun h D hD ↦ ?_, fun h D hD ↦ ?_⟩
    · rcases hD with ⟨⟨_, ⟨d, rfl⟩⟩, rfl⟩; apply Φ.injective
      rw [map_zero, quotOreLocalizationAlgEquiv_intertwines_locDerivation hΔ hS hS0 d q]
      exact h _ ⟨d, rfl⟩
    · rcases hD with ⟨d, rfl⟩
      rw [← quotOreLocalizationAlgEquiv_intertwines_locDerivation hΔ hS hS0 d q, h _ ⟨⟨_, ⟨d,
        rfl⟩⟩, rfl⟩, map_zero]
  | succ i ih =>
    rw [mem_deltaNilpotentComp_succ_iff, mem_deltaNilpotentComp_succ_iff]
    refine ⟨fun h D hD ↦ ?_, fun h D hD ↦ ?_⟩
    · rcases hD with ⟨⟨_, ⟨d, rfl⟩⟩, rfl⟩; refine (ih _).mp ?_
      rw [quotOreLocalizationAlgEquiv_intertwines_locDerivation hΔ hS hS0 d q]; exact h _ ⟨d, rfl⟩
    · rcases hD with ⟨d, rfl⟩
      rw [← quotOreLocalizationAlgEquiv_intertwines_locDerivation hΔ hS hS0 d q]
      exact (ih _).mpr (h _ ⟨⟨_, ⟨d, rfl⟩⟩, rfl⟩)
/-- Canonical $K$-algebra isomorphism
$\overline{S}^{-1} N_{\overline{\Delta}}(\overline{E}) \simeqₐ[K]
N_{\overline{\Delta}}(\overline{S}^{-1} \overline{E})$. -/
noncomputable def quotLocDeltaNilpotentAlgEquiv [OreLocalization.OreSet (quotSubmonoid S I)] {Δ :
    Set (Module.End K E)} (hΔ : ∀ δ ∈ Δ, δ ∈ TauCeti.derivationLieAlgebra K E) (hS :
    OreLocalization.IsLeftDenominatorSetWith S I) (hS0 : (S : Set E) ⊆ deltaNilpotentComp Δ 0)
    [OreLocalization.OreSet (submonoidInDeltaNilpotent (quotSubDer hΔ hS hS0) (quotSubmonoid S I))]
    : (deltaNilpotentSubalgebra (quotSubDer hΔ hS hS0))[ (submonoidInDeltaNilpotent (quotSubDer hΔ
    hS hS0) (quotSubmonoid S I))⁻¹] ≃ₐ[K] deltaNilpotentSubalgebra (quotLocDelta_der hΔ hS hS0) :=
  locDeltaNilpotentAlgEquivOfBot (quotSubDer hΔ hS hS0)
    (isLeftDenominatorSetWith_bot_quotSubmonoid hS)
    (quotSubmonoid_subset_deltaNilpotentComp_zero hΔ hS hS0)
/-- Canonical $K$-algebra isomorphism
$N_{\overline{\Delta}}(\overline{S}^{-1} \overline{E}) \simeqₐ[K] N_{\tilde{\Delta}}(S^{-1} E)$. -/
noncomputable def quotDeltaNilpotentAlgEquivLoc [OreLocalization.OreSet S] [OreLocalization.OreSet
    (quotSubmonoid S I)] {Δ : Set (Module.End K E)} (hΔ : ∀ δ ∈ Δ, δ ∈ TauCeti.derivationLieAlgebra
    K E) (hS : OreLocalization.IsLeftDenominatorSetWith S I) (hS0 : (S : Set E) ⊆
    deltaNilpotentComp Δ 0) : deltaNilpotentSubalgebra (quotLocDelta_der hΔ hS hS0) ≃ₐ[K]
    deltaNilpotentSubalgebra (locDelta_subset_derivationLieAlgebra (S := S) hΔ hS0) := by
  let Φ := quotOreLocalizationAlgEquiv (K := K) hS
  refine AlgEquiv.ofBijective
    ((Φ.toAlgHom.comp (Subalgebra.val _)).codRestrict _ fun q ↦ by
      obtain ⟨i, hi⟩ := (mem_deltaNilpotentSubalgebra_iff _).mp q.2
      exact (mem_deltaNilpotentSubalgebra_iff _).mpr ⟨i,
        (map_quotOreLocalization_locDeltaNilpotentComp hΔ hS hS0 i q.1).mpr hi⟩)
    ⟨fun _ _ hxy ↦ Subtype.ext (Φ.injective (congr_arg Subtype.val hxy)), fun ⟨x, hx⟩ ↦ ?_⟩
  obtain ⟨i, hi⟩ := (mem_deltaNilpotentSubalgebra_iff _).mp hx
  have hsymm := (map_quotOreLocalization_locDeltaNilpotentComp hΔ hS hS0 i (Φ.symm x)).mp (by simpa
    [Φ] using hi)
  exact ⟨⟨Φ.symm x, (mem_deltaNilpotentSubalgebra_iff _).mpr ⟨i, hsymm⟩⟩, Subtype.ext
    (Φ.apply_symm_apply x)⟩
/-- Canonical $K$-linear isomorphism
$\overline{S}^{-1} N_{\overline{\Delta}}(\overline{E})_i \simeqₗ[K]
N_{\overline{\Delta}}(\overline{S}^{-1} \overline{E})_i$ for every $i \ge 0$. -/
noncomputable def quotLocDeltaNilpotentCompLinearEquiv [OreLocalization.OreSet (quotSubmonoid S I)]
    {Δ : Set (Module.End K E)} (hΔ : ∀ δ ∈ Δ, δ ∈ TauCeti.derivationLieAlgebra K E) (hS :
    OreLocalization.IsLeftDenominatorSetWith S I) (hS0 : (S : Set E) ⊆ deltaNilpotentComp Δ 0)
    [OreLocalization.OreSet (submonoidInConstSubalgebra (quotSubDer hΔ hS hS0) (quotSubmonoid S
    I))] (i : ℕ) : (deltaNilpotentComp (quotDelta hΔ hS hS0) i)[ (submonoidInConstSubalgebra
    (quotSubDer hΔ hS hS0) (quotSubmonoid S I))⁻¹] ≃ₗ[K] deltaNilpotentComp (locDelta (S :=
    quotSubmonoid S I)
        (quotSubDer hΔ hS hS0)
        (quotSubmonoid_subset_deltaNilpotentComp_zero hΔ hS hS0)) i :=
  locDeltaNilpotentCompLinearEquivOfBot (quotSubDer hΔ hS hS0)
    (isLeftDenominatorSetWith_bot_quotSubmonoid hS)
    (quotSubmonoid_subset_deltaNilpotentComp_zero hΔ hS hS0) i
/-- Canonical $K$-linear isomorphism
$N_{\overline{\Delta}}(\overline{S}^{-1} \overline{E})_i \simeqₗ[K] N_{\tilde{\Delta}}(S^{-1} E)_i$
for every $i \ge 0$. -/
noncomputable def quotDeltaNilpotentCompLinearEquivLoc [OreLocalization.OreSet S]
    [OreLocalization.OreSet (quotSubmonoid S I)] {Δ : Set (Module.End K E)} (hΔ : ∀ δ ∈ Δ, δ ∈
    TauCeti.derivationLieAlgebra K E) (hS : OreLocalization.IsLeftDenominatorSetWith S I) (hS0 : (S
    : Set E) ⊆ deltaNilpotentComp Δ 0) (i : ℕ) : deltaNilpotentComp (locDelta (S := quotSubmonoid S
    I)
      (quotSubDer hΔ hS hS0)
      (quotSubmonoid_subset_deltaNilpotentComp_zero hΔ hS hS0)) i ≃ₗ[K]
      deltaNilpotentComp (locDelta (S := S) hΔ hS0) i := by
  let Φ := quotOreLocalizationAlgEquiv (K := K) hS
  refine LinearEquiv.ofBijective ((Φ.toLinearMap.comp (Submodule.subtype _)).codRestrict _ fun q ↦
    (map_quotOreLocalization_locDeltaNilpotentComp hΔ hS hS0 i q.1).mpr q.2) ⟨fun _ _ hxy ↦
    Subtype.ext (Φ.injective (congr_arg Subtype.val hxy)), fun ⟨x, hx⟩ ↦ ?_⟩
  have hsymm := (map_quotOreLocalization_locDeltaNilpotentComp hΔ hS hS0 i (Φ.symm x)).mp (by simpa
    [Φ] using hx)
  exact ⟨⟨Φ.symm x, hsymm⟩, Subtype.ext (Φ.apply_symm_apply x)⟩
end GeneralDenominatorSet
end DeltaNilpotentLocalization
end Papers.arxiv_2406_07569
