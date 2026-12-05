module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sowa, J. Fransson, "Nonlocal coherent
   states in an infinite array of boson sites", arXiv:2412.05991 (v1),
   https://arxiv.org/abs/2412.05991. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.Algebra.PontryaginDual
public import Papers.arxiv_2412_05991.FockBosonArray

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.Fourier.AddCircle

/-!
# Pontryagin Duality of $\mathbb{Q}_+$ and Fourier Analysis on the Infinite Prime Torus

Formalizes the multiplicative group $\mathbb{Q}_+$ of strictly positive rationals, its signed prime
factorization isomorphism $\mathbb{Q}_+ \simeq \bigoplus_{p} \mathbb{Z}$, the infinite prime torus
$\mathbb{T}^\omega = \prod_p \mathbb{R}/\mathbb{Z}$ with product Haar probability measure
$d\vec{\mu}$, the topological Pontryagin duality $\widehat{\mathbb{Q}}_+ \simeq \mathbb{T}^\omega$,
the unitary Fourier transform $\ell^2(\mathbb{Q}_+) \simeq L^2(\mathbb{T}^\omega, d\vec{\mu})$,
coordinate derivatives of torus characters, and unitary character-multiplication shifts, proved
under standard Lean axioms.

## Source correspondence

Corresponds to `arXiv:2412.05991v1`, Subsections 5.1--5.2 (`\label{section_FT}`, lines 746--808).

## Formalization Notes

None.
-/

public section
noncomputable section

open Complex Filter Finset Function MeasureTheory Set TopologicalSpace
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2412_05991

/-! ### Multiplicative group of positive rationals and signed prime factorization -/

/-- Multiplicative group $\mathbb{Q}_+$ of strictly positive rational numbers. -/
@[ext] structure QPos : Type where
  /-- Underlying positive rational number. -/
  val : ℚ
  /-- Strict positivity of the underlying rational number. -/
  pos : 0 < val
  deriving DecidableEq

/-- Commutative multiplicative group structure on $\mathbb{Q}_+$. -/
instance instCommGroupQPos : CommGroup QPos where
  one := ⟨1, zero_lt_one⟩
  mul u v := ⟨u.val * v.val, mul_pos u.pos v.pos⟩
  inv u := ⟨u.val⁻¹, inv_pos.mpr u.pos⟩
  div u v := ⟨u.val / v.val, div_pos u.pos v.pos⟩
  npow n u := ⟨u.val ^ n, pow_pos u.pos n⟩
  zpow n u := ⟨u.val ^ n, zpow_pos u.pos n⟩
  mul_assoc a b c := QPos.ext (mul_assoc a.val b.val c.val)
  one_mul a := QPos.ext (one_mul a.val)
  mul_one a := QPos.ext (mul_one a.val)
  inv_mul_cancel a := QPos.ext (inv_mul_cancel₀ a.pos.ne')
  mul_comm a b := QPos.ext (mul_comm a.val b.val)
  div_eq_mul_inv a b := QPos.ext (div_eq_mul_inv a.val b.val)
  npow_zero a := QPos.ext (pow_zero a.val)
  npow_succ n a := QPos.ext (pow_succ a.val n)
  zpow_zero' a := QPos.ext (zpow_zero a.val)
  zpow_succ' n a := QPos.ext <| by
    change a.val ^ ((n : ℤ) + 1) = a.val ^ (n : ℤ) * a.val
    rw [← Nat.cast_succ, zpow_natCast, zpow_natCast, pow_succ]
  zpow_neg' n a := QPos.ext (zpow_negSucc a.val n)
@[simp] theorem QPos.one_val : (1 : QPos).val = 1 := by rfl
@[simp] theorem QPos.mul_val (u v : QPos) : (u * v).val = u.val * v.val := by rfl
@[simp] theorem QPos.inv_val (u : QPos) : u⁻¹.val = u.val⁻¹ := by rfl
@[simp] theorem QPos.div_val (u v : QPos) : (u / v).val = u.val / v.val := by rfl
@[simp] theorem QPos.npow_val (u : QPos) (n : ℕ) : (u ^ n).val = u.val ^ n := by rfl
@[simp] theorem QPos.zpow_val (u : QPos) (n : ℤ) : (u ^ n).val = u.val ^ n := by rfl
/-- Countability of $\mathbb{Q}_+$. -/
instance instCountableQPos : Countable QPos :=
  Function.Injective.countable (f := QPos.val) fun _ _ ↦ QPos.ext
/-- Discrete topology on $\mathbb{Q}_+$. -/
instance instTopologicalSpaceQPos : TopologicalSpace QPos := ⊥
/-- Discrete-topology witness on $\mathbb{Q}_+$. -/
instance instDiscreteTopologyQPos : DiscreteTopology QPos := ⟨rfl⟩
/-- Topological group structure on discrete $\mathbb{Q}_+$. -/
instance instIsTopologicalGroupQPos : IsTopologicalGroup QPos where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology
/-- Canonical multiplicative embedding $\mathbb{N}_+ \hookrightarrow \mathbb{Q}_+$. -/
def pnatToQPos : ℕ+ →* QPos where
  toFun k := ⟨(k : ℕ), Nat.cast_pos.mpr k.pos⟩
  map_one' := QPos.ext (by simp)
  map_mul' _ _ := QPos.ext (by simp)
@[simp] theorem pnatToQPos_val (k : ℕ+) : (pnatToQPos k).val = (k : ℕ) := by rfl
/-- Injectivity of the canonical embedding $\mathbb{N}_+ \hookrightarrow \mathbb{Q}_+$. -/
theorem pnatToQPos_injective : Function.Injective pnatToQPos := fun _ _ h ↦
  PNat.eq (Nat.cast_injective (R := ℚ) (congrArg QPos.val h))

private def natPrimeExpFinsupp (n : ℕ) : Nat.Primes →₀ ℤ :=
  if hn : n = 0 then 0 else
    let k : ℕ+ := ⟨n, Nat.pos_of_ne_zero hn⟩
    Finsupp.onFinset (primeFactorFinset k) (fun p : Nat.Primes ↦ (n.factorization (p : ℕ) : ℤ))
      fun _ hp ↦ mem_primeFactorFinset_iff.mpr <| by_contra fun hndvd ↦
        hp (Int.natCast_eq_zero.mpr (primeExp_eq_zero_of_not_dvd (k := k) hndvd))
private theorem natPrimeExpFinsupp_apply (n : ℕ) (p : Nat.Primes) :
    natPrimeExpFinsupp n p = (n.factorization (p : ℕ) : ℤ) := by
  rw [natPrimeExpFinsupp]; split_ifs with hn; · subst hn; simp
  · rfl
private theorem natPrimeExpFinsupp_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    natPrimeExpFinsupp (m * n) = natPrimeExpFinsupp m + natPrimeExpFinsupp n := by
  ext p; simp [natPrimeExpFinsupp_apply, Nat.factorization_mul hm hn]
private theorem qpos_num_pos (w : QPos) : 0 < w.val.num := Rat.num_pos.mpr w.pos
private theorem qpos_num_natAbs_ne_zero (w : QPos) : w.val.num.natAbs ≠ 0 :=
  Int.natAbs_ne_zero.mpr (qpos_num_pos w).ne'
private def qposNumPNat (w : QPos) : ℕ+ :=
  ⟨w.val.num.natAbs, Nat.pos_of_ne_zero (qpos_num_natAbs_ne_zero w)⟩
private def qposDenPNat (w : QPos) : ℕ+ := ⟨w.val.den, w.val.den_pos⟩
private theorem qpos_val_eq_natAbs_div_den (w : QPos) :
    w.val = (w.val.num.natAbs : ℚ) / (w.val.den : ℚ) := by
  rw [← Int.cast_natCast, Int.natAbs_of_nonneg (qpos_num_pos w).le, Rat.num_div_den]
private theorem qpos_eq_pnat_div (w : QPos) :
    w = pnatToQPos (qposNumPNat w) * (pnatToQPos (qposDenPNat w))⁻¹ :=
  QPos.ext <| by
    rw [QPos.mul_val, QPos.inv_val, pnatToQPos_val, pnatToQPos_val, ← div_eq_mul_inv]
    exact qpos_val_eq_natAbs_div_den w

/-- Signed prime-exponent function $a_p(w) \in \mathbb{Z}$ satisfying $w = \prod_p p^{a_p(w)}$. -/
def qposPrimeExp (w : QPos) : Nat.Primes →₀ ℤ :=
  natPrimeExpFinsupp w.val.num.natAbs - natPrimeExpFinsupp w.val.den
@[simp] theorem qposPrimeExp_apply (w : QPos) (p : Nat.Primes) :
    qposPrimeExp w p =
      (w.val.num.natAbs.factorization (p : ℕ) : ℤ) - (w.val.den.factorization (p : ℕ) : ℤ) := by
  simp [qposPrimeExp, natPrimeExpFinsupp_apply]
@[simp] theorem qposPrimeExp_one : qposPrimeExp 1 = 0 := by ext p; simp
/-- Multiplicativity-to-additivity law $a_p(uv) = a_p(u) + a_p(v)$ on $\mathbb{Q}_+$. -/
theorem qposPrimeExp_mul (u v : QPos) :
    qposPrimeExp (u * v) = qposPrimeExp u + qposPrimeExp v := by
  have hrat : (u * v).val = u.val * v.val := rfl
  rw [qpos_val_eq_natAbs_div_den (u * v), qpos_val_eq_natAbs_div_den u,
    qpos_val_eq_natAbs_div_den v] at hrat
  have hud : (u.val.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr u.val.den_nz
  have hvd : (v.val.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr v.val.den_nz
  have huvd : ((u * v).val.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (u * v).val.den_nz
  have hcross_q : (((u * v).val.num.natAbs * (u.val.den * v.val.den) : ℕ) : ℚ) =
      (((u.val.num.natAbs * v.val.num.natAbs) * (u * v).val.den : ℕ) : ℚ) := by
    push_cast; field_simp [hud, hvd, huvd] at hrat ⊢; linarith
  have h1 := congrArg natPrimeExpFinsupp (Nat.cast_injective hcross_q)
  rw [natPrimeExpFinsupp_mul (qpos_num_natAbs_ne_zero (u * v))
      (mul_ne_zero u.val.den_nz v.val.den_nz), natPrimeExpFinsupp_mul u.val.den_nz v.val.den_nz,
    natPrimeExpFinsupp_mul (mul_ne_zero (qpos_num_natAbs_ne_zero u) (qpos_num_natAbs_ne_zero v))
      (u * v).val.den_nz,
    natPrimeExpFinsupp_mul (qpos_num_natAbs_ne_zero u) (qpos_num_natAbs_ne_zero v)] at h1
  rw [qposPrimeExp, qposPrimeExp, qposPrimeExp]; ext p
  have hp := congrArg (fun f : Nat.Primes →₀ ℤ ↦ f p) h1
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_sub, Pi.sub_apply] at hp ⊢; omega

@[simp] theorem qposPrimeExp_inv (w : QPos) : qposPrimeExp w⁻¹ = -qposPrimeExp w :=
  eq_neg_of_add_eq_zero_left (by rw [← qposPrimeExp_mul, inv_mul_cancel, qposPrimeExp_one])
@[simp] theorem qposPrimeExp_div (u v : QPos) :
    qposPrimeExp (u / v) = qposPrimeExp u - qposPrimeExp v := by
  rw [div_eq_mul_inv, qposPrimeExp_mul, qposPrimeExp_inv, sub_eq_add_neg]
@[simp] theorem qposPrimeExp_pow (w : QPos) (n : ℕ) :
    qposPrimeExp (w ^ n) = n • qposPrimeExp w := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, qposPrimeExp_mul, ih, succ_nsmul]
@[simp] theorem qposPrimeExp_zpow (w : QPos) (n : ℤ) :
    qposPrimeExp (w ^ n) = n • qposPrimeExp w := by
  cases n <;> simp [qposPrimeExp_pow, negSucc_zsmul]
/-- Prime exponent of `pnatToQPos k` at $p$ equals `(primeExp p k : ℤ)`. -/
theorem qposPrimeExp_pnat (k : ℕ+) (p : Nat.Primes) :
    qposPrimeExp (pnatToQPos k) p = (primeExp p k : ℤ) := by simp [pnatToQPos, primeExp]
@[simp] theorem qposPrimeExp_prime (p : Nat.Primes) :
    qposPrimeExp (pnatToQPos (p : ℕ+)) = Finsupp.single p 1 := by
  ext q; rw [qposPrimeExp_pnat, primeExp_prime, Finsupp.single_apply]; split_ifs with h1 h2 h2
  <;> [rfl; exact False.elim (h2 h1.symm); exact False.elim (h1 h2.symm); rfl]
/-- Support of `qposPrimeExp (pnatToQPos k)` equals `primeFactorFinset k`. -/
theorem support_qposPrimeExp_pnat (k : ℕ+) :
    (qposPrimeExp (pnatToQPos k)).support = primeFactorFinset k := by
  ext p; rw [Finsupp.mem_support_iff, qposPrimeExp_pnat, Int.natCast_ne_zero,
    mem_primeFactorFinset_iff]
  exact ⟨fun h ↦ by_contra fun hnd ↦ h (primeExp_eq_zero_of_not_dvd hnd),
    fun h ↦ (primeExp_pos_of_dvd h).ne'⟩

/-- A positive rational $w \in \mathbb{Q}_+$ has nonnegative prime exponents at all primes if and
only if $w$ lies in the image of $\mathbb{N}_+$. -/
theorem qposPrimeExp_nonneg_iff_mem_range_pnatToQPos (w : QPos) :
    (∀ p : Nat.Primes, 0 ≤ qposPrimeExp w p) ↔ w ∈ Set.range pnatToQPos := by
  refine ⟨fun hnonneg ↦ ?_, fun ⟨k, hk⟩ p ↦ hk ▸ qposPrimeExp_pnat k p ▸ Int.natCast_nonneg _⟩
  have hden : w.val.den = 1 := by
    by_contra hne
    obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hne
    have hnot_dvd : ¬ p ∣ w.val.num.natAbs := fun hnum_dvd ↦
      hp_prime.not_dvd_one (w.val.reduced.gcd_eq_one ▸ Nat.dvd_gcd hnum_dvd hp_dvd)
    have hpos := hp_prime.factorization_pos_of_dvd w.val.den_nz hp_dvd
    have hzero := Nat.factorization_eq_zero_of_not_dvd hnot_dvd
    have hlt := (qposPrimeExp_apply w ⟨p, hp_prime⟩).symm ▸ hnonneg ⟨p, hp_prime⟩
    change 0 ≤ (w.val.num.natAbs.factorization p : ℤ) - (w.val.den.factorization p : ℤ) at hlt
    rw [hzero] at hlt; omega
  refine ⟨qposNumPNat w, QPos.ext ?_⟩
  rw [pnatToQPos_val, qpos_val_eq_natAbs_div_den w, hden]; simp [qposNumPNat]

private def qposPrimeExpHom : QPos →* Multiplicative (Nat.Primes →₀ ℤ) where
  toFun w := Multiplicative.ofAdd (qposPrimeExp w)
  map_one' := by rw [qposPrimeExp_one, ofAdd_zero]
  map_mul' u v := by rw [qposPrimeExp_mul, ofAdd_add]
private def finsuppToQPosHom : Multiplicative (Nat.Primes →₀ ℤ) →* QPos where
  toFun a := a.toAdd.prod fun p n ↦ pnatToQPos (p : ℕ+) ^ n
  map_one' := by rw [toAdd_one, Finsupp.prod_zero_index]
  map_mul' a b := by
    rw [toAdd_mul]; exact Finsupp.prod_add_index' (fun _ ↦ zpow_zero _) (fun _ _ _ ↦ zpow_add _ _ _)
/-- Prime-power reconstruction $w = \prod_p p^{a_p(w)}$ in $\mathbb{Q}_+$. -/
theorem prod_qposPrimeExp_eq_self (w : QPos) :
    (qposPrimeExp w).prod (fun p n ↦ pnatToQPos (p : ℕ+) ^ n) = w := by
  let Φ : QPos →* QPos := finsuppToQPosHom.comp qposPrimeExpHom
  have hprime : ∀ p : Nat.Primes, Φ (pnatToQPos (p : ℕ+)) = pnatToQPos (p : ℕ+) := fun p ↦ by
    change (qposPrimeExp (pnatToQPos (p : ℕ+))).prod (fun q n ↦ pnatToQPos (q : ℕ+) ^ n) = _
    rw [qposPrimeExp_prime, Finsupp.prod_single_index (zpow_zero _), zpow_one]
  have hpnat : ∀ k : ℕ+, Φ (pnatToQPos k) = pnatToQPos k := fun k ↦ by
    have hkeq : pnatToQPos k = ∏ p ∈ primeFactorFinset k, pnatToQPos (p : ℕ+) ^ primeExp p k := by
      conv_lhs => rw [← prod_primeExp_eq_self k]
      simp [map_prod, map_pow]
    rw [hkeq, map_prod]; exact Finset.prod_congr rfl fun p _ ↦ by rw [map_pow, hprime]
  change Φ w = w; rw [qpos_eq_pnat_div w, map_mul, map_inv, hpnat, hpnat]
private theorem qposPrimeExp_finsuppToQPosHom (b : Nat.Primes →₀ ℤ) :
    qposPrimeExp (finsuppToQPosHom (Multiplicative.ofAdd b)) = b := by
  induction b using Finsupp.induction_linear with
  | zero => rw [ofAdd_zero, map_one, qposPrimeExp_one]
  | add f g hf hg => rw [ofAdd_add, map_mul, qposPrimeExp_mul, hf, hg]
  | single p n =>
      change qposPrimeExp ((Finsupp.single p n).prod fun q m ↦ pnatToQPos (q : ℕ+) ^ m) = _
      rw [Finsupp.prod_single_index (zpow_zero _), qposPrimeExp_zpow, qposPrimeExp_prime,
        Finsupp.smul_single, smul_eq_mul, mul_one]
/-- Canonical multiplicative isomorphism $\mathbb{Q}_+ \simeq \bigoplus_p \mathbb{Z}$ given by
signed prime factorization $w = \prod_p p^{a_p(w)}$. -/
def qposEquivFinsupp : QPos ≃* Multiplicative (Nat.Primes →₀ ℤ) where
  toFun := qposPrimeExpHom
  invFun := finsuppToQPosHom
  left_inv w := prod_qposPrimeExp_eq_self w
  right_inv a := Multiplicative.toAdd.injective (qposPrimeExp_finsuppToQPosHom a.toAdd)
  map_mul' := qposPrimeExpHom.map_mul'
@[simp] theorem qposEquivFinsupp_apply (w : QPos) :
    (qposEquivFinsupp w).toAdd = qposPrimeExp w := by rfl
@[simp] theorem qposEquivFinsupp_symm_apply (a : Multiplicative (Nat.Primes →₀ ℤ)) :
    qposEquivFinsupp.symm a = a.toAdd.prod (fun p n ↦ pnatToQPos (p : ℕ+) ^ n) := by rfl
/-- Injectivity of the signed prime-exponent map `qposPrimeExp`. -/
theorem qposPrimeExp_injective : Function.Injective qposPrimeExp := fun _ _ h ↦
  qposEquivFinsupp.injective (Multiplicative.toAdd.injective h)
@[simp] theorem qposPrimeExp_eq_zero_iff (w : QPos) : qposPrimeExp w = 0 ↔ w = 1 :=
  ⟨fun h ↦ qposPrimeExp_injective (h.trans qposPrimeExp_one.symm), fun h ↦ h ▸ qposPrimeExp_one⟩

/-! ### Infinite prime torus, product Haar probability measure, and Pontryagin duality -/

/-- Infinite prime torus $\mathbb{T}^\omega = \prod_p (\mathbb{R}/\mathbb{Z})$ indexed by primes. -/
abbrev PrimeTorus : Type := Nat.Primes → UnitAddCircle
/-- Product Haar probability measure $d\vec{\mu} = \bigotimes_p d\mu_p$ on `PrimeTorus`. -/
noncomputable def torusMeasure : Measure PrimeTorus :=
  Measure.infinitePi fun _ : Nat.Primes ↦ AddCircle.haarAddCircle
theorem torusMeasure_def :
    torusMeasure = Measure.infinitePi (fun _ : Nat.Primes ↦ AddCircle.haarAddCircle) := by rfl
/-- `torusMeasure` is a Borel probability measure on `PrimeTorus`. -/
instance instIsProbabilityMeasureTorusMeasure : IsProbabilityMeasure torusMeasure := by
  rw [torusMeasure_def]; infer_instance
private theorem unitAddCircle_haar_eq_volume :
    (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume := by
  have h := AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)); simp at h; exact h.symm
private theorem equivIoc_unitAddCircle_coe (a x : ℝ) (hx1 : x ∈ Set.Ioc a (a + (1 : ℝ))) :
    AddCircle.equivIoc (1 : ℝ) a (x : UnitAddCircle) = ⟨x, hx1⟩ :=
  (AddCircle.equivIoc (1 : ℝ) a).eq_symm_apply.mp rfl
private theorem eq_preimage_measurableEquivIoc (a b : ℝ) (hba : b - a ≤ 1) :
    (QuotientAddGroup.mk '' Set.Ioc a b : Set UnitAddCircle) =
      AddCircle.measurableEquivIoc (T := (1 : ℝ)) a ⁻¹' (Subtype.val ⁻¹' Set.Ioc a b) := by
  ext z; simp only [Set.mem_image, Set.mem_preimage, AddCircle.measurableEquivIoc]
  refine ⟨?_, fun hz ↦ ⟨(AddCircle.equivIoc (1 : ℝ) a z : ℝ), hz,
    (AddCircle.equivIoc (1 : ℝ) a).left_inv z⟩⟩
  rintro ⟨x, hx, rfl⟩
  change ((AddCircle.equivIoc (1 : ℝ) a (x : UnitAddCircle) : Set.Ioc a (a + 1)) : ℝ) ∈ Set.Ioc a b
  rwa [equivIoc_unitAddCircle_coe a x ⟨hx.1, by linarith [hx.2]⟩]
private theorem measurableSet_mk_image_Ioc (a b : ℝ) (hba : b - a ≤ 1) :
    MeasurableSet (QuotientAddGroup.mk '' Set.Ioc a b : Set UnitAddCircle) := by
  rw [eq_preimage_measurableEquivIoc a b hba]
  exact (measurableSet_Ioc.preimage measurable_subtype_coe).preimage
    (AddCircle.measurableEquivIoc (T := (1 : ℝ)) a).measurable
private theorem haarAddCircle_mk_image_Ioc (a b : ℝ) (hba : b - a ≤ 1) :
    AddCircle.haarAddCircle (QuotientAddGroup.mk '' Set.Ioc a b : Set UnitAddCircle) =
      ENNReal.ofReal (b - a) := by
  let U : Set UnitAddCircle := QuotientAddGroup.mk '' Set.Ioc a b
  rw [unitAddCircle_haar_eq_volume,
    AddCircle.add_projection_respects_measure (T := (1 : ℝ)) a (measurableSet_mk_image_Ioc a b hba)]
  have hinter : QuotientAddGroup.mk ⁻¹' U ∩ Set.Ioc a (a + (1 : ℝ)) = Set.Ioc a b := by
    ext y; simp only [Set.mem_inter_iff, Set.mem_preimage]
    refine ⟨fun ⟨hyU, hyIoc⟩ ↦ ?_, fun hy ↦ ⟨⟨y, hy, rfl⟩, hy.1, by linarith [hy.2]⟩⟩
    rw [show U = _ from eq_preimage_measurableEquivIoc a b hba] at hyU
    simp only [Set.mem_preimage, AddCircle.measurableEquivIoc] at hyU
    change ((AddCircle.equivIoc (1 : ℝ) a (y : UnitAddCircle) : Set.Ioc a (a + 1)) : ℝ) ∈
      Set.Ioc a b at hyU
    rwa [equivIoc_unitAddCircle_coe a y hyIoc] at hyU
  rw [hinter, Real.volume_Ioc]
/-- Cylinder-set probability formula on `PrimeTorus` for intervals of length at most $1$. -/
theorem torusMeasure_cylinder_Ioc (F : Finset Nat.Primes) (a b : Nat.Primes → ℝ)
    (hab : ∀ p ∈ F, a p ≤ b p ∧ b p - a p ≤ 1) :
    torusMeasure (Set.pi F (fun p ↦ QuotientAddGroup.mk '' Set.Ioc (a p) (b p))) =
      ∏ p ∈ F, ENNReal.ofReal (b p - a p) := by
  rw [torusMeasure_def, Measure.infinitePi_pi (fun _ : Nat.Primes ↦ AddCircle.haarAddCircle)
    (fun p hp ↦ measurableSet_mk_image_Ioc (a p) (b p) (hab p hp).2)]
  exact Finset.prod_congr rfl fun p hp ↦ haarAddCircle_mk_image_Ioc (a p) (b p) (hab p hp).2
private def primeTorusToPontryaginDualFun (μ : PrimeTorus) : PontryaginDual QPos where
  toFun w := (qposPrimeExp w).prod fun p n ↦ AddCircle.toCircle (n • μ p)
  map_one' := by simp
  map_mul' u v := by
    rw [qposPrimeExp_mul]; exact Finsupp.prod_add_index' (fun _ ↦ by simp) fun _ _ _ ↦ by
      rw [add_zsmul, AddCircle.toCircle_add]
  continuous_toFun := continuous_of_discreteTopology
private theorem primeTorusToPontryaginDualFun_prime (μ : PrimeTorus) (p : Nat.Primes) :
    primeTorusToPontryaginDualFun μ (pnatToQPos (p : ℕ+)) = AddCircle.toCircle (μ p) := by
  change (qposPrimeExp (pnatToQPos (p : ℕ+))).prod (fun q n ↦ AddCircle.toCircle (n • μ q)) = _
  rw [qposPrimeExp_prime, Finsupp.prod_single_index (by simp), one_zsmul]
private theorem continuous_finset_prod_aux {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [CommMonoid β] [ContinuousMul β] {ι : Type*} (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x : α ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
/-- Topological group isomorphism $\widehat{\mathbb{Q}}_+ \simeq \mathbb{T}^\omega$. -/
noncomputable def pontryaginDualQPosEquiv : PontryaginDual QPos ≃ₜ* Multiplicative PrimeTorus where
  toFun χ := Multiplicative.ofAdd fun p ↦
    (AddCircle.homeomorphCircle one_ne_zero).symm (χ (pnatToQPos (p : ℕ+)))
  invFun μ := primeTorusToPontryaginDualFun μ.toAdd
  left_inv χ := PontryaginDual.ext fun w ↦ by
    conv_rhs => rw [← prod_qposPrimeExp_eq_self w]
    rw [map_finsuppProd]
    change (qposPrimeExp w).prod (fun p n ↦ AddCircle.toCircle
      (n • (AddCircle.homeomorphCircle one_ne_zero).symm (χ (pnatToQPos (p : ℕ+))))) = _
    refine Finsupp.prod_congr fun p _ ↦ ?_
    rw [AddCircle.toCircle_zsmul, ← AddCircle.homeomorphCircle_apply one_ne_zero,
      Homeomorph.apply_symm_apply, map_zpow]
  right_inv μ := Multiplicative.toAdd.injective <| by
    rw [toAdd_ofAdd]; ext p; rw [primeTorusToPontryaginDualFun_prime,
      ← AddCircle.homeomorphCircle_apply one_ne_zero, Homeomorph.symm_apply_apply]
  map_mul' χ ψ := Multiplicative.toAdd.injective <| by
    simp only [toAdd_mul, toAdd_ofAdd]; ext p
    apply (AddCircle.homeomorphCircle one_ne_zero).injective
    rw [Pi.add_apply, Homeomorph.apply_symm_apply, AddCircle.homeomorphCircle_apply,
      AddCircle.toCircle_add, ← AddCircle.homeomorphCircle_apply one_ne_zero,
      ← AddCircle.homeomorphCircle_apply one_ne_zero, Homeomorph.apply_symm_apply,
      Homeomorph.apply_symm_apply]; rfl
  continuous_toFun := by
    change Continuous fun (χ : QPos →ₜ* Circle) (p : Nat.Primes) ↦
      (AddCircle.homeomorphCircle one_ne_zero).symm (χ (pnatToQPos (p : ℕ+)))
    exact continuous_pi fun p ↦ (AddCircle.homeomorphCircle one_ne_zero).symm.continuous.comp
      (continuous_eval_const (pnatToQPos (p : ℕ+)))
  continuous_invFun := by
    change Continuous (primeTorusToPontryaginDualFun : PrimeTorus → (QPos →ₜ* Circle))
    refine ContinuousMonoidHom.continuous_of_continuous_uncurry _ ?_
    rw [continuous_prod_of_discrete_right]; intro w
    change Continuous fun μ : PrimeTorus ↦
      ∏ p ∈ (qposPrimeExp w).support, AddCircle.toCircle (qposPrimeExp w p • μ p)
    exact continuous_finset_prod_aux _ _ fun p _ ↦
      AddCircle.continuous_toCircle.comp ((continuous_zsmul _).comp (continuous_apply p))

@[simp] theorem pontryaginDualQPosEquiv_apply (χ : PontryaginDual QPos) (p : Nat.Primes) :
    (pontryaginDualQPosEquiv χ).toAdd p =
      (AddCircle.homeomorphCircle one_ne_zero).symm (χ (pnatToQPos (p : ℕ+))) := by rfl
@[simp] theorem pontryaginDualQPosEquiv_symm_apply (μ : PrimeTorus) (w : QPos) :
    pontryaginDualQPosEquiv.symm (Multiplicative.ofAdd μ) w =
      (qposPrimeExp w).prod (fun p n ↦ AddCircle.toCircle (n • μ p)) := by rfl

/-! ### Continuous torus characters, orthonormal Hilbert basis, and unitary Fourier transform -/

/-- Continuous character $\mu \mapsto \exp(2\pi i \vec{w} \cdot \vec{\mu})$ on `PrimeTorus`. -/
noncomputable def torusChar (w : QPos) : C(PrimeTorus, ℂ) :=
  ∏ p ∈ (qposPrimeExp w).support,
    (fourier (T := (1 : ℝ)) (qposPrimeExp w p)).comp ⟨Function.eval p, continuous_apply p⟩
@[simp] theorem torusChar_apply (w : QPos) (μ : PrimeTorus) :
    torusChar w μ =
      ∏ p ∈ (qposPrimeExp w).support, fourier (T := (1 : ℝ)) (qposPrimeExp w p) (μ p) := by
  simp [torusChar]
/-- `torusChar w` agrees with the complex coercion of `pontryaginDualQPosEquiv.symm`. -/
theorem coe_pontryaginDualQPosEquiv_symm_apply (μ : PrimeTorus) (w : QPos) :
    (pontryaginDualQPosEquiv.symm (Multiplicative.ofAdd μ) w : ℂ) = torusChar w μ := by
  rw [pontryaginDualQPosEquiv_symm_apply, torusChar_apply, Finsupp.prod]
  exact map_prod (Submonoid.subtype (Submonoid.unitSphere ℂ) : Circle →* ℂ) _ _
/-- Product formula for `torusChar w` over any finite superset of `(qposPrimeExp w).support`. -/
theorem torusChar_apply_of_subset {w : QPos} {F : Finset Nat.Primes}
    (hF : (qposPrimeExp w).support ⊆ F) (μ : PrimeTorus) :
    torusChar w μ = ∏ p ∈ F, fourier (T := (1 : ℝ)) (qposPrimeExp w p) (μ p) :=
  (torusChar_apply w μ).trans <|
    Finset.prod_subset hF fun p _ hp ↦ by rw [Finsupp.notMem_support_iff.mp hp, fourier_zero]
@[simp] theorem torusChar_one : torusChar 1 = 1 := by ext μ; simp
/-- Multiplicativity $\chi_{uv} = \chi_u \chi_v$ of characters indexed by $\mathbb{Q}_+$. -/
theorem torusChar_mul (u v : QPos) : torusChar (u * v) = torusChar u * torusChar v := by
  ext μ
  have hsub : (qposPrimeExp (u * v)).support ⊆
      (qposPrimeExp u).support ∪ (qposPrimeExp v).support :=
    qposPrimeExp_mul u v ▸ Finsupp.support_add
  rw [ContinuousMap.mul_apply, torusChar_apply_of_subset hsub,
    torusChar_apply_of_subset Finset.subset_union_left,
    torusChar_apply_of_subset Finset.subset_union_right, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p _ ↦ by
    rw [qposPrimeExp_mul, Finsupp.coe_add, Pi.add_apply, fourier_add]
@[simp] theorem torusChar_inv (w : QPos) : torusChar w⁻¹ = star (torusChar w) := by
  ext μ; rw [ContinuousMap.star_apply, RCLike.star_def, torusChar_apply, torusChar_apply,
    qposPrimeExp_inv, Finsupp.support_neg, map_prod]
  exact Finset.prod_congr rfl fun p _ ↦ by rw [Finsupp.coe_neg, Pi.neg_apply, fourier_neg]
/-- Evaluation of `torusChar` at a prime `p` extracts the single-site character $e^{2\pi i \mu_p}$.
-/
theorem torusChar_prime_apply (p : Nat.Primes) (μ : PrimeTorus) :
    torusChar (pnatToQPos (p : ℕ+)) μ = fourier (T := (1 : ℝ)) 1 (μ p) := by
  have hsub : (qposPrimeExp (pnatToQPos (p : ℕ+))).support ⊆ {p} :=
    qposPrimeExp_prime p ▸ Finsupp.support_single_subset
  rw [torusChar_apply_of_subset hsub, Finset.prod_singleton, qposPrimeExp_prime,
    Finsupp.single_eq_same]
/-- Evaluation of every torus character at $0 \in \mathbb{T}^\omega$ equals $1$. -/
theorem torusChar_eval_zero (w : QPos) : torusChar w 0 = 1 :=
  (torusChar_apply w 0).trans <| Finset.prod_eq_one fun p _ ↦ fourier_eval_zero (qposPrimeExp w p)
/-- Additivity-to-multiplicativity law $\chi_w(\vec{\mu} + \vec{\nu}) = \chi_w(\vec{\mu})
\chi_w(\vec{\nu})$ on `PrimeTorus`. -/
theorem torusChar_eval_add (w : QPos) (μ ν : PrimeTorus) :
    torusChar w (μ + ν) = torusChar w μ * torusChar w ν := by
  rw [torusChar_apply, torusChar_apply, torusChar_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p _ ↦ by
    simp only [Pi.add_apply, fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]
/-- Negation law $\chi_w(-\vec{\mu}) = \overline{\chi_w(\vec{\mu})}$ on `PrimeTorus`. -/
theorem torusChar_eval_neg (w : QPos) (μ : PrimeTorus) :
    torusChar w (-μ) = star (torusChar w μ) := by
  rw [torusChar_apply, torusChar_apply, RCLike.star_def, map_prod]
  exact Finset.prod_congr rfl fun p _ ↦ by
    simp only [Pi.neg_apply, fourier_apply, zsmul_neg, AddCircle.toCircle_neg,
      Circle.coe_inv_eq_conj]
/-- Pointwise unit modulus $\|\chi_w(\vec{\mu})\| = 1$ on `PrimeTorus`. -/
theorem norm_torusChar_apply (w : QPos) (μ : PrimeTorus) : ‖torusChar w μ‖ = 1 := by
  rw [← coe_pontryaginDualQPosEquiv_symm_apply]; exact Circle.norm_coe _

/-- $L^2(\mathbb{T}^\omega, d\vec{\mu})$ Fourier mode corresponding to $w \in \mathbb{Q}_+$. -/
noncomputable def torusCharLp (w : QPos) : Lp ℂ 2 torusMeasure :=
  (torusChar w).toLp 2 torusMeasure ℂ
theorem torusCharLp_def (w : QPos) : torusCharLp w = (torusChar w).toLp 2 torusMeasure ℂ := by rfl
/-- Almost-everywhere representative of `torusCharLp w`. -/
theorem coeFn_torusCharLp (w : QPos) :
    (torusCharLp w : PrimeTorus → ℂ) =ᵐ[torusMeasure] torusChar w :=
  ContinuousMap.coeFn_toLp (p := 2) torusMeasure (𝕜 := ℂ) (torusChar w)
@[simp] theorem torusCharLp_one :
    torusCharLp 1 = (1 : C(PrimeTorus, ℂ)).toLp 2 torusMeasure ℂ := by
  rw [torusCharLp_def, torusChar_one]

/-- Expectation of a torus character under `torusMeasure` vanishes for $w \ne 1$ and equals $1$ at
$w = 1$. -/
theorem integral_torusChar (w : QPos) :
    (∫ μ, torusChar w μ ∂torusMeasure) = if w = 1 then 1 else 0 := by
  by_cases hw : w = 1
  · subst hw; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hw h)]
    let F : Finset Nat.Primes := (qposPrimeExp w).support
    let g : (Π _ : F, UnitAddCircle) → ℂ := fun x ↦
      ∏ p : F, fourier (T := (1 : ℝ)) (qposPrimeExp w p.1) (x p)
    have hg_cont : Continuous g := continuous_finset_prod_aux _ _ fun p _ ↦
      (fourier (T := (1 : ℝ)) _).continuous.comp (continuous_apply p)
    have hcomp : ∀ μ : PrimeTorus, torusChar w μ = g (F.restrict μ) := fun μ ↦
      (torusChar_apply w μ).trans
        (Finset.prod_attach F fun p ↦ fourier (T := (1 : ℝ)) (qposPrimeExp w p) (μ p)).symm
    simp_rw [hcomp]
    rw [torusMeasure_def, ← MeasureTheory.integral_map (Finset.measurable_restrict F).aemeasurable
        hg_cont.aestronglyMeasurable, Measure.infinitePi_map_restrict,
      MeasureTheory.integral_fintype_prod_eq_prod
        (fun p : F ↦ fun t : UnitAddCircle ↦ fourier (T := (1 : ℝ)) (qposPrimeExp w p.1) t)]
    obtain ⟨p₀, hp₀⟩ := Finsupp.support_nonempty_iff.mpr ((qposPrimeExp_eq_zero_iff w).not.mpr hw)
    refine Finset.prod_eq_zero (Finset.mem_univ ⟨p₀, hp₀⟩) ?_
    have horth : ⟪fourierLp (T := (1 : ℝ)) 2 0, fourierLp (T := (1 : ℝ)) 2 (qposPrimeExp w p₀)⟫_ℂ =
        0 := orthonormal_fourier.2 (Finsupp.mem_support_iff.mp hp₀).symm
    rw [MeasureTheory.L2.inner_def] at horth
    have hae : (fun t : UnitAddCircle ↦
          inner ℂ (fourierLp (T := (1 : ℝ)) 2 0 t)
            (fourierLp (T := (1 : ℝ)) 2 (qposPrimeExp w p₀) t)) =ᵐ[AddCircle.haarAddCircle]
        fun t : UnitAddCircle ↦ fourier (T := (1 : ℝ)) (qposPrimeExp w p₀) t := by
      filter_upwards [coeFn_fourierLp (T := (1 : ℝ)) 2 0,
        coeFn_fourierLp (T := (1 : ℝ)) 2 (qposPrimeExp w p₀)] with t ht0 htn
      rw [ht0, htn, RCLike.inner_apply, fourier_zero]; simp
    rwa [MeasureTheory.integral_congr_ae hae] at horth

@[simp] theorem inner_torusCharLp (u v : QPos) :
    ⟪torusCharLp u, torusCharLp v⟫_ℂ = if u = v then 1 else 0 := by
  rw [MeasureTheory.L2.inner_def]
  have hae : (fun μ : PrimeTorus ↦ inner ℂ (torusCharLp u μ) (torusCharLp v μ)) =ᵐ[torusMeasure]
      fun μ : PrimeTorus ↦ torusChar (u⁻¹ * v) μ := by
    filter_upwards [coeFn_torusCharLp u, coeFn_torusCharLp v] with μ hu hv
    rw [hu, hv, RCLike.inner_apply, mul_comm, ← RCLike.star_def, ← ContinuousMap.star_apply,
      ← torusChar_inv, ← ContinuousMap.mul_apply, ← torusChar_mul]
  rw [MeasureTheory.integral_congr_ae hae, integral_torusChar]
  by_cases huv : u = v
  · subst huv; simp
  · have hne : u⁻¹ * v ≠ 1 := by rwa [Ne, inv_mul_eq_one]
    simp [huv, hne]

/-- Orthonormality of the Fourier modes `{torusCharLp w | w : QPos}` in $L^2(\mathbb{T}^\omega)$. -/
theorem orthonormal_torusCharLp : Orthonormal ℂ torusCharLp :=
  orthonormal_iff_ite.mpr inner_torusCharLp

private def torusCharStarSubalgebra : StarSubalgebra ℂ C(PrimeTorus, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (Set.range torusChar)
  star_mem' := by
    change Algebra.adjoin ℂ (Set.range torusChar) ≤ star (Algebra.adjoin ℂ (Set.range torusChar))
    refine Algebra.adjoin_le ?_
    rintro _ ⟨w, rfl⟩; exact Algebra.subset_adjoin ⟨w⁻¹, torusChar_inv w⟩
private theorem torusCharStarSubalgebra_coe :
    torusCharStarSubalgebra.toSubalgebra.toSubmodule = Submodule.span ℂ (Set.range torusChar) := by
  apply Algebra.adjoin_eq_span_of_subset
  refine Set.Subset.trans
    (fun x ↦ Submonoid.closure_induction (fun _ ↦ id) ⟨1, torusChar_one⟩ ?_) Submodule.subset_span
  rintro _ _ _ _ ⟨u, rfl⟩ ⟨v, rfl⟩; exact ⟨u * v, torusChar_mul u v⟩

/-- Uniform density of the $\mathbb{C}$-span of `torusChar` in $C(\mathbb{T}^\omega)$. -/
theorem span_torusChar_closure_eq_top :
    (Submodule.span ℂ (Set.range torusChar)).topologicalClosure = ⊤ := by
  have hsep : torusCharStarSubalgebra.SeparatesPoints := fun μ ν hne ↦ by
    obtain ⟨p, hp⟩ := Function.ne_iff.mp hne
    refine ⟨torusChar (pnatToQPos (p : ℕ+)), ⟨torusChar (pnatToQPos (p : ℕ+)),
      Algebra.subset_adjoin ⟨pnatToQPos (p : ℕ+), rfl⟩, rfl⟩, ?_⟩
    simp only [torusChar_prime_apply]
    intro heq; apply hp; apply (AddCircle.homeomorphCircle one_ne_zero).injective; apply Subtype.ext
    simpa [AddCircle.homeomorphCircle_apply, fourier_apply] using heq
  rw [← torusCharStarSubalgebra_coe]
  exact congr_arg (Subalgebra.toSubmodule <| StarSubalgebra.toSubalgebra ·)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
      torusCharStarSubalgebra hsep)

/-- Totality of `{torusCharLp w | w : QPos}` in $L^2(\mathbb{T}^\omega, d\vec{\mu})$. -/
theorem span_torusCharLp_closure_eq_top :
    (Submodule.span ℂ (Set.range torusCharLp)).topologicalClosure = ⊤ := by
  let L : C(PrimeTorus, ℂ) →L[ℂ] Lp ℂ 2 torusMeasure :=
    ContinuousMap.toLp (E := ℂ) 2 torusMeasure ℂ
  have himg : L '' (Submodule.span ℂ (Set.range torusChar) : Set C(PrimeTorus, ℂ)) =
      (Submodule.span ℂ (Set.range torusCharLp) : Set (Lp ℂ 2 torusMeasure)) := by
    change L.toLinearMap '' (Submodule.span ℂ (Set.range torusChar) : Set C(PrimeTorus, ℂ)) = _
    rw [← Submodule.map_coe L.toLinearMap, LinearMap.map_span, ← Set.range_comp]; rfl
  rw [← Submodule.dense_iff_topologicalClosure_eq_top, ← himg]
  exact (ContinuousMap.toLp_denseRange ℂ torusMeasure ℂ (p := 2) (by norm_num)).dense_image
    L.continuous (Submodule.dense_iff_topologicalClosure_eq_top.mpr span_torusChar_closure_eq_top)

/-- Canonical Hilbert basis of $L^2(\mathbb{T}^\omega, d\vec{\mu})$ indexed by $\mathbb{Q}_+$. -/
noncomputable def hilbertBasisTorusChar : HilbertBasis QPos ℂ (Lp ℂ 2 torusMeasure) :=
  HilbertBasis.mk orthonormal_torusCharLp span_torusCharLp_closure_eq_top.ge
@[simp] theorem hilbertBasisTorusChar_apply (w : QPos) : hilbertBasisTorusChar w = torusCharLp w :=
  by simp [hilbertBasisTorusChar]
@[simp] theorem hilbertBasisTorusChar_repr_apply (f : Lp ℂ 2 torusMeasure) (w : QPos) :
    hilbertBasisTorusChar.repr f w = ⟪torusCharLp w, f⟫_ℂ := by
  rw [hilbertBasisTorusChar.repr_apply_apply, hilbertBasisTorusChar_apply]

/-- Unitary Fourier transform $\mathrm{FT} : \ell^2(\mathbb{Q}_+) \simeq_{\ell i}
L^2(\mathbb{T}^\omega, d\vec{\mu})$ sending $\delta_w \mapsto e^{2\pi i \vec{w}\cdot\vec{\mu}}$. -/
noncomputable def qposFourier : lp (fun _ : QPos ↦ ℂ) 2 ≃ₗᵢ[ℂ] Lp ℂ 2 torusMeasure :=
  hilbertBasisTorusChar.repr.symm
theorem qposFourier_def : qposFourier = hilbertBasisTorusChar.repr.symm := by rfl
/-- Action of `qposFourier` on the point mass $\delta_w$. -/
theorem qposFourier_single_one (w : QPos) :
    qposFourier (lp.single 2 w 1) = torusCharLp w := by
  rw [qposFourier_def, hilbertBasisTorusChar.repr_symm_single, hilbertBasisTorusChar_apply]
@[simp] theorem qposFourier_single (w : QPos) (c : ℂ) :
    qposFourier (lp.single 2 w c) = c • torusCharLp w := by
  have hsingle : (lp.single 2 w c : lp (fun _ : QPos ↦ ℂ) 2) = c • lp.single 2 w 1 := by
    ext u; by_cases h : u = w <;> simp [lp.single_apply, h]
  rw [hsingle, map_smul, qposFourier_single_one]
@[simp] theorem qposFourier_symm_torusCharLp (w : QPos) :
    qposFourier.symm (torusCharLp w) = lp.single 2 w 1 :=
  qposFourier.injective (by rw [qposFourier.apply_symm_apply, qposFourier_single_one])
@[simp] theorem qposFourier_symm_apply (f : Lp ℂ 2 torusMeasure) (w : QPos) :
    qposFourier.symm f w = ⟪torusCharLp w, f⟫_ℂ := hilbertBasisTorusChar_repr_apply f w
/-- Unconditional $L^2(\mathbb{T}^\omega)$ Fourier series for $z \in \ell^2(\mathbb{Q}_+)$. -/
theorem hasSum_qposFourier (z : lp (fun _ : QPos ↦ ℂ) 2) :
    HasSum (fun w : QPos ↦ z w • torusCharLp w) (qposFourier z) := by
  simpa [qposFourier_def] using hilbertBasisTorusChar.hasSum_repr (qposFourier z)

/-! ### Coordinate partial derivatives and unitary character-multiplication shifts -/

/-- Partial derivative along prime coordinate $\mu_p$ of `torusChar w`:
$\partial_{\mu_p} e^{2\pi i \vec{w}\cdot\vec{\mu}} =
2\pi i a_p(w) e^{2\pi i \vec{w}\cdot\vec{\mu}}$. -/
theorem hasDerivAt_torusChar_coord (p : Nat.Primes) (w : QPos) (μ : PrimeTorus) :
    HasDerivAt (fun t : ℝ ↦ torusChar w (Function.update μ p (μ p + (t : UnitAddCircle))))
      ((2 * Real.pi * Complex.I) * (qposPrimeExp w p : ℂ) * torusChar w μ) 0 := by
  classical
  have hfun : (fun t : ℝ ↦ torusChar w (Function.update μ p (μ p + (t : UnitAddCircle)))) =
      fun t : ℝ ↦
        torusChar w μ * fourier (T := (1 : ℝ)) (qposPrimeExp w p) (t : UnitAddCircle) := by
    ext t
    have hupd : Function.update μ p (μ p + (t : UnitAddCircle)) =
        μ + Pi.single p (t : UnitAddCircle) := by ext q; by_cases hqp : q = p <;> simp [hqp]
    have hsingle : torusChar w (Pi.single p (t : UnitAddCircle)) =
        fourier (T := (1 : ℝ)) (qposPrimeExp w p) (t : UnitAddCircle) := by
      rw [torusChar_apply]; by_cases hp : p ∈ (qposPrimeExp w).support
      · rw [Finset.prod_eq_single p (fun q _ hqp ↦ by simp [Pi.single_eq_of_ne hqp])
          (fun hnot ↦ False.elim (hnot hp))]; simp
      · rw [Finsupp.notMem_support_iff.mp hp, fourier_zero]
        refine Finset.prod_eq_one fun q hq ↦ ?_
        have hqp : q ≠ p := fun h ↦ hp (h ▸ hq)
        rw [Pi.single_eq_of_ne hqp, fourier_eval_zero]
    rw [hupd, torusChar_eval_add, hsingle]
  rw [hfun]
  refine ((hasDerivAt_fourier (T := (1 : ℝ)) (qposPrimeExp w p) 0).const_mul
    (torusChar w μ)).congr_deriv ?_
  rw [show ((0 : ℝ) : UnitAddCircle) = 0 from QuotientAddGroup.mk_zero _, fourier_eval_zero]
  push_cast; ring

/-- Normalized coordinate derivative $(2\pi i)^{-1} \partial_{\mu_p}$ extracts $a_p(w)$. -/
theorem one_div_two_pi_I_mul_deriv_torusChar_coord (p : Nat.Primes) (w : QPos) (μ : PrimeTorus) :
    (1 / (2 * Real.pi * Complex.I)) *
        deriv (fun t : ℝ ↦ torusChar w (Function.update μ p (μ p + (t : UnitAddCircle)))) 0 =
      (qposPrimeExp w p : ℂ) * torusChar w μ := by
  rw [(hasDerivAt_torusChar_coord p w μ).deriv]
  have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := mul_ne_zero
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  field_simp [hne]
private theorem eLpNorm_mul_torusChar (u : QPos) (f : Lp ℂ 2 torusMeasure) :
    eLpNorm (fun μ : PrimeTorus ↦ torusChar u μ * f μ) 2 torusMeasure = eLpNorm f 2 torusMeasure :=
  eLpNorm_congr_norm_ae
    ((torusChar u).continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Lp.aestronglyMeasurable f)
    (Filter.Eventually.of_forall fun μ ↦ by rw [norm_mul, norm_torusChar_apply, one_mul])
private theorem memLp_mul_torusChar (u : QPos) (f : Lp ℂ 2 torusMeasure) :
    MemLp (fun μ : PrimeTorus ↦ torusChar u μ * f μ) 2 torusMeasure := by
  rw [MemLp, eLpNorm_mul_torusChar]; exact Lp.memLp f
private noncomputable def mulTorusCharFun (u : QPos) (f : Lp ℂ 2 torusMeasure) :
    Lp ℂ 2 torusMeasure := (memLp_mul_torusChar u f).toLp _
private theorem coeFn_mulTorusCharFun (u : QPos) (f : Lp ℂ 2 torusMeasure) :
    (mulTorusCharFun u f : PrimeTorus → ℂ) =ᵐ[torusMeasure] fun μ ↦ torusChar u μ * f μ :=
  MemLp.coeFn_toLp (memLp_mul_torusChar u f)
private theorem mulTorusCharFun_mul (u v : QPos) (f : Lp ℂ 2 torusMeasure) :
    mulTorusCharFun u (mulTorusCharFun v f) = mulTorusCharFun (u * v) f :=
  Lp.ext_iff.mpr <| by
    filter_upwards [coeFn_mulTorusCharFun u (mulTorusCharFun v f), coeFn_mulTorusCharFun v f,
      coeFn_mulTorusCharFun (u * v) f] with μ h1 h2 h3
    rw [h1, h2, h3, torusChar_mul, ContinuousMap.mul_apply, mul_assoc]
/-- Unitary multiplication operator on $L^2(\mathbb{T}^\omega)$ by $\chi_u(\vec{\mu})$. -/
noncomputable def mulTorusChar (u : QPos) : Lp ℂ 2 torusMeasure ≃ₗᵢ[ℂ] Lp ℂ 2 torusMeasure where
  toFun := mulTorusCharFun u
  invFun := mulTorusCharFun u⁻¹
  left_inv f := (mulTorusCharFun_mul u⁻¹ u f).trans <| Lp.ext_iff.mpr <| by
    filter_upwards [coeFn_mulTorusCharFun (u⁻¹ * u) f] with μ h; simpa [inv_mul_cancel] using h
  right_inv f := (mulTorusCharFun_mul u u⁻¹ f).trans <| Lp.ext_iff.mpr <| by
    filter_upwards [coeFn_mulTorusCharFun (u * u⁻¹) f] with μ h; simpa [mul_inv_cancel] using h
  map_add' f g := Lp.ext_iff.mpr <| by
    filter_upwards [coeFn_mulTorusCharFun u (f + g), Lp.coeFn_add f g,
      Lp.coeFn_add (mulTorusCharFun u f) (mulTorusCharFun u g),
      coeFn_mulTorusCharFun u f, coeFn_mulTorusCharFun u g] with μ hfg h1 h2 hf hg
    rw [hfg, h1, Pi.add_apply, mul_add, h2, Pi.add_apply, hf, hg]
  map_smul' c f := Lp.ext_iff.mpr <| by
    filter_upwards [coeFn_mulTorusCharFun u (c • f), Lp.coeFn_smul c f,
      Lp.coeFn_smul c (mulTorusCharFun u f), coeFn_mulTorusCharFun u f] with μ hcf h1 h2 hf
    rw [RingHom.id_apply, h2, Pi.smul_apply, hcf, h1, Pi.smul_apply, hf, smul_eq_mul, smul_eq_mul]
    ring
  norm_map' f := by
    change ‖(memLp_mul_torusChar u f).toLp _‖ = ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_mul_torusChar]
/-- Almost-everywhere multiplication formula for `mulTorusChar u`. -/
theorem coeFn_mulTorusChar (u : QPos) (f : Lp ℂ 2 torusMeasure) :
    (mulTorusChar u f : PrimeTorus → ℂ) =ᵐ[torusMeasure] fun μ ↦ torusChar u μ * f μ :=
  coeFn_mulTorusCharFun u f
@[simp] theorem mulTorusChar_symm (u : QPos) : (mulTorusChar u).symm = mulTorusChar u⁻¹ :=
  LinearIsometryEquiv.ext fun _ ↦ rfl
@[simp] theorem mulTorusChar_torusCharLp (u w : QPos) :
    mulTorusChar u (torusCharLp w) = torusCharLp (w * u) :=
  Lp.ext_iff.mpr <| by
    filter_upwards [coeFn_mulTorusChar u (torusCharLp w), coeFn_torusCharLp w,
      coeFn_torusCharLp (w * u)] with μ hmul hw hwu
    rw [hmul, hw, hwu, mul_comm, ← ContinuousMap.mul_apply, ← torusChar_mul]
/-- Fourier-coefficient shift under multiplication by $\chi_u$. -/
theorem qposFourier_symm_mulTorusChar (u : QPos) (f : Lp ℂ 2 torusMeasure) (w : QPos) :
    qposFourier.symm (mulTorusChar u f) w = qposFourier.symm f (w * u⁻¹) := by
  rw [qposFourier_symm_apply, qposFourier_symm_apply,
    ← (mulTorusChar u).inner_map_map (torusCharLp (w * u⁻¹)) f,
    mulTorusChar_torusCharLp, inv_mul_cancel_right]
/-- Unitary multiplication operator by $e^{2\pi i \mu_p}$ on $L^2(\mathbb{T}^\omega)$. -/
noncomputable def mulTorusPrime (p : Nat.Primes) :
    Lp ℂ 2 torusMeasure ≃ₗᵢ[ℂ] Lp ℂ 2 torusMeasure := mulTorusChar (pnatToQPos (p : ℕ+))
theorem mulTorusPrime_def (p : Nat.Primes) :
    mulTorusPrime p = mulTorusChar (pnatToQPos (p : ℕ+)) := by rfl
/-- Almost-everywhere multiplication formula for `mulTorusPrime p`. -/
theorem coeFn_mulTorusPrime (p : Nat.Primes) (f : Lp ℂ 2 torusMeasure) :
    (mulTorusPrime p f : PrimeTorus → ℂ) =ᵐ[torusMeasure]
      fun μ ↦ fourier (T := (1 : ℝ)) 1 (μ p) * f μ := by
  filter_upwards [coeFn_mulTorusChar (pnatToQPos (p : ℕ+)) f] with μ hμ
  rw [mulTorusPrime_def, hμ, torusChar_prime_apply]
@[simp] theorem mulTorusPrime_torusCharLp (p : Nat.Primes) (w : QPos) :
    mulTorusPrime p (torusCharLp w) = torusCharLp (w * pnatToQPos (p : ℕ+)) :=
  mulTorusChar_torusCharLp (pnatToQPos (p : ℕ+)) w
@[simp] theorem mulTorusPrime_symm_torusCharLp (p : Nat.Primes) (w : QPos) :
    (mulTorusPrime p).symm (torusCharLp w) = torusCharLp (w * (pnatToQPos (p : ℕ+))⁻¹) := by
  rw [mulTorusPrime_def, mulTorusChar_symm, mulTorusChar_torusCharLp]

/-! ### Isometric zero-extension $\ell^2(\mathbb{N}_+) \hookrightarrow \ell^2(\mathbb{Q}_+)$ -/

private theorem lp_norm_sq_tsum {ι : Type*} (z : lp (fun _ : ι ↦ ℂ) 2) :
    ‖z‖ ^ 2 = ∑' i : ι, ‖z i‖ ^ 2 := by
  rw [← Real.rpow_two]; have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) z
  simp only [ENNReal.toReal_ofNat] at h; exact h.trans (tsum_congr fun _ ↦ Real.rpow_two _)
private noncomputable def extendQPos (v : ℕ+ → ℂ) (w : QPos) : ℂ :=
  by classical exact Function.extend pnatToQPos v (0 : QPos → ℂ) w
private theorem extendQPos_pnat (v : ℕ+ → ℂ) (k : ℕ+) : extendQPos v (pnatToQPos k) = v k := by
  classical exact pnatToQPos_injective.extend_apply v (0 : QPos → ℂ) k
private theorem extendQPos_notMem (v : ℕ+ → ℂ) {w : QPos} (hw : w ∉ Set.range pnatToQPos) :
    extendQPos v w = 0 := by classical exact Function.extend_apply' v (0 : QPos → ℂ) w hw
/-- Isometric zero-extension $\ell^2(\mathbb{N}_+) \hookrightarrow \ell^2(\mathbb{Q}_+)$. -/
noncomputable def bosonToQPosL2 : BosonFock →ₗᵢ[ℂ] lp (fun _ : QPos ↦ ℂ) 2 where
  toFun v := ⟨extendQPos v, memℓp_gen <| by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    refine (pnatToQPos_injective.summable_iff (f := fun w : QPos ↦ ‖extendQPos v w‖ ^ 2)
      fun w hw ↦ by rw [extendQPos_notMem v hw, norm_zero, sq, mul_zero]).mp
        ((summable_lp_norm_sq v).congr fun k ↦ by
          dsimp only [Function.comp_apply]; rw [extendQPos_pnat])⟩
  map_add' u v := lp.ext <| funext fun w ↦ by
    change extendQPos (u + v) w = extendQPos u w + extendQPos v w
    by_cases hw : w ∈ Set.range pnatToQPos
    · rcases hw with ⟨k, rfl⟩; simp [extendQPos_pnat]
    · simp [extendQPos_notMem _ hw]
  map_smul' c v := lp.ext <| funext fun w ↦ by
    change extendQPos (c • v) w = c * extendQPos v w
    by_cases hw : w ∈ Set.range pnatToQPos
    · rcases hw with ⟨k, rfl⟩; simp [extendQPos_pnat]
    · simp [extendQPos_notMem _ hw]
  norm_map' v := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [lp_norm_sq_tsum, lp_norm_sq_tsum, ← pnatToQPos_injective.tsum_eq fun w hw ↦
      by_contra fun hn ↦ hw (by
        change ‖extendQPos v w‖ ^ 2 = 0; rw [extendQPos_notMem v hn, norm_zero, sq, mul_zero])]
    exact tsum_congr fun k ↦ by
      change ‖extendQPos v (pnatToQPos k)‖ ^ 2 = ‖v k‖ ^ 2; rw [extendQPos_pnat]
@[simp] theorem bosonToQPosL2_apply_pnat (v : BosonFock) (k : ℕ+) :
    bosonToQPosL2 v (pnatToQPos k) = v k := extendQPos_pnat v k
/-- Zero-extension property of `bosonToQPosL2` outside the image of $\mathbb{N}_+$. -/
theorem bosonToQPosL2_apply_of_notMem_range (v : BosonFock) {w : QPos}
    (hw : w ∉ Set.range pnatToQPos) : bosonToQPosL2 v w = 0 := extendQPos_notMem v hw
@[simp] theorem bosonToQPosL2_ket (k : ℕ+) :
    bosonToQPosL2 (ket k) = lp.single 2 (pnatToQPos k) 1 := by
  ext w; by_cases hw : w ∈ Set.range pnatToQPos
  · rcases hw with ⟨j, rfl⟩; by_cases hjk : j = k
    · subst hjk; simp [lp.single_apply]
    · simp [ket_apply, lp.single_apply, hjk, pnatToQPos_injective.ne hjk]
  · simp [bosonToQPosL2_apply_of_notMem_range _ hw, lp.single_apply,
      show w ≠ pnatToQPos k from fun h ↦ hw ⟨k, h.symm⟩]

end Papers.arxiv_2412_05991
