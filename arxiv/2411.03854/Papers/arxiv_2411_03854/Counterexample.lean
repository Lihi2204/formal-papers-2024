module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Kiss, Itay Londner, Máté
   Matolcsi, Gábor Somlai, "Functional tilings and the Coven-Meyerowitz tiling conditions",
   arXiv:2411.03854, https://arxiv.org/abs/2411.03854. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03854.Defs
public import Papers.arxiv_2411_03854.AutoCorrAveraging
public import Papers.arxiv_2411_03854.AveragedCuboids

import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum
import PaperLib.NumberTheory.Sieve.Kloosterman
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.2: Counterexample to the Functional Coven–Meyerowitz Problem

Formalization of Section 4.2 (`L811–907`) and Section 1.3 (`\label{prob3}` L426–428,
`\label{main}` L434–436, non-origination L438) of Kiss, Londner, Matolcsi, and Somlai
(*Functional Tilings and the Coven-Meyerowitz Tiling Conditions*, `arXiv:2411.03854`,
*Discrete Analysis* 2025:18, DOI: `10.19086/da.144131`). Defines `counterF`, `counterG` on
$\mathbb{Z}/(p^4 q^2)\mathbb{Z}$ ($p < q < p^2$), proves $\widehat{f} = p^2 q f$,
$\widehat{g} = p^2 q g$, `(T1)`, failure of `(T2)`, `main_theorem`,
`not_functionalPdTilingT2Problem`, non-origination from tilings, and cuboid checks.

## Formalization Notes

None.
-/

public section

open Polynomial
open scoped BigOperators

namespace Papers.arxiv_2411_03854

/-! ### Section 4.2.1: Step-Class Coefficient Tables and Stratum Functions -/

/-- Coefficient table $c_{M/(p^\alpha q^\beta)}$ of $f$ on $\mathbb{Z}/(p^4 q^2)\mathbb{Z}$. -/
noncomputable def counterFCoeff (p q α β : ℕ) : ℝ := match α, β with
  | 0, 0 => 1 | 0, 2 => ((q : ℝ) - p) / (q * (q - 1)) | 1, 1 => 1 / ((q : ℝ) - 1)
  | 1, 2 => ((q : ℝ) - p) / (q * (q - 1)) | 3, 0 => ((q : ℝ) - p) / (p * (q - 1))
  | 2, 0 => ((q : ℝ) ^ 2 - p * q + p ^ 2 - q) / (p * q * (q - 1))
  | 2, 1 => ((p : ℝ) ^ 2 - q) / (p * q * (q - 1))
  | 4, 2 => 1 / ((p : ℝ) ^ 2 * (q - 1)) | _, _ => 0

/-- Definitional formula for `counterFCoeff`. -/
theorem counterFCoeff_def (p q α β : ℕ) : counterFCoeff p q α β = match α, β with
    | 0, 0 => 1 | 0, 2 => ((q : ℝ) - p) / (q * (q - 1)) | 1, 1 => 1 / ((q : ℝ) - 1)
    | 1, 2 => ((q : ℝ) - p) / (q * (q - 1)) | 3, 0 => ((q : ℝ) - p) / (p * (q - 1))
    | 2, 0 => ((q : ℝ) ^ 2 - p * q + p ^ 2 - q) / (p * q * (q - 1))
    | 2, 1 => ((p : ℝ) ^ 2 - q) / (p * q * (q - 1))
    | 4, 2 => 1 / ((p : ℝ) ^ 2 * (q - 1)) | _, _ => 0 := by rfl

/-- Coefficient table $\nu_{M/(p^\alpha q^\beta)}$ of $g$ on $\mathbb{Z}/(p^4 q^2)\mathbb{Z}$. -/
noncomputable def counterGCoeff (p q α β : ℕ) : ℝ :=
  let d : ℝ := 2 * (p : ℝ) * (q : ℝ) - (p : ℝ) ^ 2 - (q : ℝ)
  match α, β with
  | 0, 0 => 1 | 0, 1 => (p : ℝ) * (q - p) / d | 1, 0 => (q : ℝ) * (p - 1) / d
  | 2, 2 => 1 / d | 3, 1 => (q : ℝ) / (p * d) | 3, 2 => ((p : ℝ) - 1) / (p * d)
  | 4, 0 => ((q : ℝ) - p) / (p * d) | 4, 1 => ((q : ℝ) - p) / (p * d) | _, _ => 0

/-- Definitional formula for `counterGCoeff`. -/
theorem counterGCoeff_def (p q α β : ℕ) : counterGCoeff p q α β =
    let d : ℝ := 2 * (p : ℝ) * (q : ℝ) - (p : ℝ) ^ 2 - (q : ℝ)
    match α, β with
    | 0, 0 => 1 | 0, 1 => (p : ℝ) * (q - p) / d | 1, 0 => (q : ℝ) * (p - 1) / d
    | 2, 2 => 1 / d | 3, 1 => (q : ℝ) / (p * d) | 3, 2 => ((p : ℝ) - 1) / (p * d)
    | 4, 0 => ((q : ℝ) - p) / (p * d) | 4, 1 => ((q : ℝ) - p) / (p * d) | _, _ => 0 := by rfl

/-- Step function $f : \mathbb{Z}/(p^4 q^2)\mathbb{Z} \to \mathbb{R}$ with values
`counterFCoeff p q α β` on $R_{p^{4 - \alpha} q^{2 - \beta}}$. -/
noncomputable def counterF (p q : ℕ) [NeZero (p ^ 4 * q ^ 2)] : ZMod (p ^ 4 * q ^ 2) → ℝ :=
  ∑ α ∈ Finset.range 5, ∑ β ∈ Finset.range 3, counterFCoeff p q α β •
    ZMod.setRealWeight (ZMod.gcdStratum (p ^ 4 * q ^ 2) (p ^ (4 - α) * q ^ (2 - β)))

/-- Function-level definitional formula for `counterF`. -/
theorem counterF_def (p q : ℕ) [NeZero (p ^ 4 * q ^ 2)] : counterF p q =
    ∑ α ∈ Finset.range 5, ∑ β ∈ Finset.range 3, counterFCoeff p q α β •
      ZMod.setRealWeight (ZMod.gcdStratum (p ^ 4 * q ^ 2) (p ^ (4 - α) * q ^ (2 - β))) := by rfl

/-- Pointwise evaluation formula for `counterF`. -/
@[simp, grind =]
theorem counterF_apply (p q : ℕ) [NeZero (p ^ 4 * q ^ 2)] (z : ZMod (p ^ 4 * q ^ 2)) :
    counterF p q z = ∑ α ∈ Finset.range 5, ∑ β ∈ Finset.range 3, counterFCoeff p q α β *
      ZMod.setRealWeight (ZMod.gcdStratum (p ^ 4 * q ^ 2) (p ^ (4 - α) * q ^ (2 - β))) z := by
  simp [counterF_def]

/-- Partner step function $g : \mathbb{Z}/(p^4 q^2)\mathbb{Z} \to \mathbb{R}$ with values
`counterGCoeff p q α β` on $R_{p^{4 - \alpha} q^{2 - \beta}}$. -/
noncomputable def counterG (p q : ℕ) [NeZero (p ^ 4 * q ^ 2)] : ZMod (p ^ 4 * q ^ 2) → ℝ :=
  ∑ α ∈ Finset.range 5, ∑ β ∈ Finset.range 3, counterGCoeff p q α β •
    ZMod.setRealWeight (ZMod.gcdStratum (p ^ 4 * q ^ 2) (p ^ (4 - α) * q ^ (2 - β)))

/-- Function-level definitional formula for `counterG`. -/
theorem counterG_def (p q : ℕ) [NeZero (p ^ 4 * q ^ 2)] : counterG p q =
    ∑ α ∈ Finset.range 5, ∑ β ∈ Finset.range 3, counterGCoeff p q α β •
      ZMod.setRealWeight (ZMod.gcdStratum (p ^ 4 * q ^ 2) (p ^ (4 - α) * q ^ (2 - β))) := by rfl

/-- Pointwise evaluation formula for `counterG`. -/
@[simp, grind =]
theorem counterG_apply (p q : ℕ) [NeZero (p ^ 4 * q ^ 2)] (z : ZMod (p ^ 4 * q ^ 2)) :
    counterG p q z = ∑ α ∈ Finset.range 5, ∑ β ∈ Finset.range 3, counterGCoeff p q α β *
      ZMod.setRealWeight (ZMod.gcdStratum (p ^ 4 * q ^ 2) (p ^ (4 - α) * q ^ (2 - β))) z := by
  simp [counterG_def]

private lemma coprime_pow_of_prime_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (a b : ℕ) : Nat.Coprime (p ^ a) (q ^ b) := ((Nat.coprime_primes hp hq).mpr hpq).pow a b

private lemma mem_range_le {n k : ℕ} (h : k ∈ Finset.range (n + 1)) : k ≤ n :=
  Nat.lt_succ_iff.mp (Finset.mem_range.mp h)

private lemma pow_mul_pow_inj {p q a₁ b₁ a₂ b₂ : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (h : p ^ a₁ * q ^ b₁ = p ^ a₂ * q ^ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hf := congrArg Nat.factorization h
  simp only [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
    hp.factorization_pow, hq.factorization_pow] at hf
  exact ⟨by simpa [hpq.symm] using DFunLike.congr_fun hf p,
    by simpa [hpq] using DFunLike.congr_fun hf q⟩

private lemma eq_pow_mul_pow_of_dvd_p4q2 {p q d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hd : d ∣ p ^ 4 * q ^ 2) :
    ∃ α ∈ Finset.range 5, ∃ β ∈ Finset.range 3, d = p ^ (4 - α) * q ^ (2 - β) := by
  obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ := Nat.dvd_mul.mp hd
  obtain ⟨a, ha, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd₁
  obtain ⟨b, hb, rfl⟩ := (Nat.dvd_prime_pow hq).mp hd₂
  exact ⟨4 - a, Finset.mem_range.mpr (by omega), 2 - b, Finset.mem_range.mpr (by omega),
    by rw [Nat.sub_sub_self ha, Nat.sub_sub_self hb]⟩

private lemma mem_gcdStratum_exists_pair {p q : ℕ} [NeZero (p ^ 4 * q ^ 2)]
    (hp : p.Prime) (hq : q.Prime) (z : ZMod (p ^ 4 * q ^ 2)) : ∃ α ∈ Finset.range 5,
      ∃ β ∈ Finset.range 3, z ∈ ZMod.gcdStratum (p ^ 4 * q ^ 2) (p ^ (4 - α) * q ^ (2 - β)) :=
  let ⟨α, hα, β, hβ, hEq⟩ := eq_pow_mul_pow_of_dvd_p4q2 hp hq (Nat.gcd_dvd_right z.val _)
  ⟨α, hα, β, hβ, ZMod.mem_gcdStratum_iff.mpr hEq⟩

private lemma gcd_natCast_mod_eq {M a : ℕ} : Nat.gcd ((a : ZMod M).val) M = Nat.gcd a M := by
  rw [ZMod.val_natCast, ← Nat.gcd_rec M a, Nat.gcd_comm]

private lemma cast_pow_mul_pow_mem {p q α β : ℕ} [NeZero (p ^ 4 * q ^ 2)] :
    ((p ^ (4 - α) * q ^ (2 - β) : ℕ) : ZMod (p ^ 4 * q ^ 2)) ∈
      ZMod.gcdStratum (p ^ 4 * q ^ 2) (p ^ (4 - α) * q ^ (2 - β)) :=
  ZMod.mem_gcdStratum_iff.mpr <| gcd_natCast_mod_eq.trans <| Nat.gcd_eq_left <|
    mul_dvd_mul (pow_dvd_pow p (Nat.sub_le _ _)) (pow_dvd_pow q (Nat.sub_le _ _))

private lemma isStepFun_stratumSum {p q : ℕ} [NeZero (p ^ 4 * q ^ 2)] (c : ℕ → ℕ → ℝ) :
    ZMod.IsStepFun (p ^ 4 * q ^ 2) (∑ α ∈ Finset.range 5, ∑ β ∈ Finset.range 3, c α β •
      ZMod.setRealWeight (ZMod.gcdStratum (p ^ 4 * q ^ 2) (p ^ (4 - α) * q ^ (2 - β)))) :=
  ZMod.mem_stepSubmodule_iff.mp <| Submodule.sum_mem _ fun _ _ ↦ Submodule.sum_mem _ fun _ _ ↦
    Submodule.smul_mem _ _ <| ZMod.mem_stepSubmodule_iff.mpr <|
      ZMod.isStepFun_setRealWeight_gcdStratum _ _

private lemma stratumSum_apply_stratum {p q α β : ℕ} [NeZero (p ^ 4 * q ^ 2)] (c : ℕ → ℕ → ℝ)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hα : α ≤ 4) (hβ : β ≤ 2)
    {z : ZMod (p ^ 4 * q ^ 2)}
    (hz : z ∈ ZMod.gcdStratum (p ^ 4 * q ^ 2) (p ^ (4 - α) * q ^ (2 - β))) :
    (∑ α' ∈ Finset.range 5, ∑ β' ∈ Finset.range 3, c α' β' • ZMod.setRealWeight
      (ZMod.gcdStratum (p ^ 4 * q ^ 2) (p ^ (4 - α') * q ^ (2 - β')))) z = c α β := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.sum_product' (f := fun α' β' ↦ c α' β' * ZMod.setRealWeight
    (ZMod.gcdStratum (p ^ 4 * q ^ 2) (p ^ (4 - α') * q ^ (2 - β'))) z),
    Finset.sum_eq_single_of_mem (α, β) (by simp; omega) fun x hx hne ↦ by
      rw [ZMod.setRealWeight_apply, ite_eq_right_iff.mpr fun hz' ↦ False.elim <| hne <| by
        have := pow_mul_pow_inj hp hq hpq ((ZMod.mem_gcdStratum_iff.mp hz').symm.trans
          (ZMod.mem_gcdStratum_iff.mp hz))
        simp only [Finset.mem_product, Finset.mem_range] at hx; ext <;> omega, mul_zero]]
  simp [ZMod.setRealWeight_apply, hz]

/-- `counterF p q` is an exact-$\gcd$ step function on $\mathbb{Z}/(p^4 q^2)\mathbb{Z}$. -/
theorem isStepFun_counterF (p q : ℕ) [NeZero (p ^ 4 * q ^ 2)] :
    ZMod.IsStepFun (p ^ 4 * q ^ 2) (counterF p q) :=
  (counterF_def p q).symm ▸ isStepFun_stratumSum _

/-- `counterG p q` is an exact-$\gcd$ step function on $\mathbb{Z}/(p^4 q^2)\mathbb{Z}$. -/
theorem isStepFun_counterG (p q : ℕ) [NeZero (p ^ 4 * q ^ 2)] :
    ZMod.IsStepFun (p ^ 4 * q ^ 2) (counterG p q) :=
  (counterG_def p q).symm ▸ isStepFun_stratumSum _

/-- On $R_{p^{4-\alpha} q^{2-\beta}}$, `counterF p q` equals `counterFCoeff p q α β`. -/
theorem counterF_apply_stratum {p q α β : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hα : α ≤ 4) (hβ : β ≤ 2) {z : ZMod (p ^ 4 * q ^ 2)} :
    let _ : NeZero (p ^ 4 * q ^ 2) :=
      ⟨mul_ne_zero (pow_ne_zero 4 hp.ne_zero) (pow_ne_zero 2 hq.ne_zero)⟩
    z ∈ ZMod.gcdStratum (p ^ 4 * q ^ 2) (p ^ (4 - α) * q ^ (2 - β)) →
      counterF p q z = counterFCoeff p q α β := by
  intro _ hz
  exact (congrFun (counterF_def p q) z).trans (stratumSum_apply_stratum _ hp hq hpq hα hβ hz)

/-- On $R_{p^{4-\alpha} q^{2-\beta}}$, `counterG p q` equals `counterGCoeff p q α β`. -/
theorem counterG_apply_stratum {p q α β : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hα : α ≤ 4) (hβ : β ≤ 2) {z : ZMod (p ^ 4 * q ^ 2)} :
    let _ : NeZero (p ^ 4 * q ^ 2) :=
      ⟨mul_ne_zero (pow_ne_zero 4 hp.ne_zero) (pow_ne_zero 2 hq.ne_zero)⟩
    z ∈ ZMod.gcdStratum (p ^ 4 * q ^ 2) (p ^ (4 - α) * q ^ (2 - β)) →
      counterG p q z = counterGCoeff p q α β := by
  intro _ hz
  exact (congrFun (counterG_def p q) z).trans (stratumSum_apply_stratum _ hp hq hpq hα hβ hz)

/-- Normalization at $0$: `counterF p q 0 = 1`. -/
theorem counterF_zero_eq_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    let _ : NeZero (p ^ 4 * q ^ 2) :=
      ⟨mul_ne_zero (pow_ne_zero 4 hp.ne_zero) (pow_ne_zero 2 hq.ne_zero)⟩
    counterF p q 0 = 1 := by
  intro _
  exact (counterF_apply_stratum (α := 0) (β := 0) hp hq hpq (by decide) (by decide)
    (by simp)).trans (by simp [counterFCoeff_def])

/-- Normalization at $0$: `counterG p q 0 = 1`. -/
theorem counterG_zero_eq_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    let _ : NeZero (p ^ 4 * q ^ 2) :=
      ⟨mul_ne_zero (pow_ne_zero 4 hp.ne_zero) (pow_ne_zero 2 hq.ne_zero)⟩
    counterG p q 0 = 1 := by
  intro _
  exact (counterG_apply_stratum (α := 0) (β := 0) hp hq hpq (by decide) (by decide)
    (by simp)).trans (by simp [counterGCoeff_def])

private lemma prime_pos_real {p : ℕ} (hp : p.Prime) : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos

private lemma prime_sub_one_pos_real {p : ℕ} (hp : p.Prime) : (0 : ℝ) < (p : ℝ) - 1 :=
  sub_pos.mpr (by exact_mod_cast hp.one_lt)

private lemma denom_counterG_pos {p q : ℕ} (hp : p.Prime) (hpq : p < q) :
    0 < 2 * (p : ℝ) * (q : ℝ) - (p : ℝ) ^ 2 - (q : ℝ) := by
  nlinarith [Nat.one_lt_cast (α := ℝ).mpr hp.one_lt, Nat.cast_lt (α := ℝ).mpr hpq]

private lemma counterF_pos_facts {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hqp2 : q < p ^ 2) : (0 : ℝ) < p ∧ (0 : ℝ) < q ∧ (0 : ℝ) < q - 1 ∧ (0 : ℝ) < q - p ∧
      (0 : ℝ) < (p : ℝ) ^ 2 - q ∧ (0 : ℝ) < q ^ 2 - p * q + p ^ 2 - q := by
  have := prime_pos_real hq; have : (p : ℝ) < q := by exact_mod_cast hpq
  have : (q : ℝ) < p ^ 2 := by exact_mod_cast hqp2
  exact ⟨prime_pos_real hp, ‹_›, prime_sub_one_pos_real hq, sub_pos.mpr ‹_›, sub_pos.mpr ‹_›,
    by nlinarith⟩

/-- Nonnegativity of `counterF p q` under $p < q < p^2$. -/
theorem counterF_nonneg {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hqp2 : q < p ^ 2)
    (z : ZMod (p ^ 4 * q ^ 2)) :
    let _ : NeZero (p ^ 4 * q ^ 2) :=
      ⟨mul_ne_zero (pow_ne_zero 4 hp.ne_zero) (pow_ne_zero 2 hq.ne_zero)⟩
    0 ≤ counterF p q z := by
  intro _
  obtain ⟨α, hα, β, hβ, hz⟩ := mem_gcdStratum_exists_pair hp hq z
  rw [counterF_apply_stratum hp hq hpq.ne (mem_range_le hα) (mem_range_le hβ) hz]
  rcases counterF_pos_facts hp hq hpq hqp2 with ⟨_, _, _, _, _, _⟩
  fin_cases hα <;> fin_cases hβ <;> (simp only [counterFCoeff_def]; positivity)

/-- Nonnegativity of `counterG p q` under $p < q$. -/
theorem counterG_nonneg {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (z : ZMod (p ^ 4 * q ^ 2)) :
    let _ : NeZero (p ^ 4 * q ^ 2) :=
      ⟨mul_ne_zero (pow_ne_zero 4 hp.ne_zero) (pow_ne_zero 2 hq.ne_zero)⟩
    0 ≤ counterG p q z := by
  intro _
  obtain ⟨α, hα, β, hβ, hz⟩ := mem_gcdStratum_exists_pair hp hq z
  rw [counterG_apply_stratum hp hq hpq.ne (mem_range_le hα) (mem_range_le hβ) hz]
  have := prime_pos_real hp; have := prime_pos_real hq; have := prime_sub_one_pos_real hp
  have : (0 : ℝ) < q - p := sub_pos.mpr (by exact_mod_cast hpq); have := denom_counterG_pos hp hpq
  fin_cases hα <;> fin_cases hβ <;> (simp only [counterGCoeff_def]; positivity)

/-- Disjointness of nonzero supports: for $z \ne 0$, `counterF p q z = 0 ∨ counterG p q z = 0`. -/
theorem counterF_disjoint_support {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {z : ZMod (p ^ 4 * q ^ 2)} (hz : z ≠ 0) :
    let _ : NeZero (p ^ 4 * q ^ 2) :=
      ⟨mul_ne_zero (pow_ne_zero 4 hp.ne_zero) (pow_ne_zero 2 hq.ne_zero)⟩
    counterF p q z = 0 ∨ counterG p q z = 0 := by
  intro _
  obtain ⟨α, hα, β, hβ, hz_str⟩ := mem_gcdStratum_exists_pair hp hq z
  rw [counterF_apply_stratum hp hq hpq (mem_range_le hα) (mem_range_le hβ) hz_str,
    counterG_apply_stratum hp hq hpq (mem_range_le hα) (mem_range_le hβ) hz_str]
  have hnot00 : ¬ (α = 0 ∧ β = 0) :=
    fun ⟨h1, h2⟩ ↦ hz (by simpa [h1, h2, gcdStratum_self_eq_singleton_zero] using hz_str)
  fin_cases hα <;> fin_cases hβ <;> simp_all [counterFCoeff_def, counterGCoeff_def]

/-! ### Section 4.2.2: Fourier Eigenfunction Identity and Functional pd-Tiling -/

private lemma div_p4q2_pow_mul_pow {p q α β : ℕ} (hp : p.Prime) (hq : q.Prime) (hα : α ≤ 4)
    (hβ : β ≤ 2) : (p ^ 4 * q ^ 2) / (p ^ α * q ^ β) = p ^ (4 - α) * q ^ (2 - β) :=
  Nat.div_eq_of_eq_mul_right (mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)) <| by
    rw [mul_mul_mul_comm, ← pow_add, ← pow_add, Nat.add_sub_cancel' hα, Nat.add_sub_cancel' hβ]

private def primePowRam (p k a : ℕ) : ℝ :=
  if k = 0 then 1 else if k ≤ a then (p : ℝ) ^ k - (p : ℝ) ^ (k - 1)
  else if k - 1 ≤ a then -((p : ℝ) ^ (k - 1)) else 0

private lemma pow_dvd_iff_le_of_gcd_eq {p N B n a b k : ℕ} (hp : p.Prime) (hcop : Nat.Coprime p B)
    (hkN : k ≤ N) (hgcd : Nat.gcd n (p ^ N * B) = p ^ a * b) (hb : b ∣ B) : p ^ k ∣ n ↔ k ≤ a :=
  ⟨fun hkn ↦ (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp (((hcop.coprime_dvd_right hb).pow_left
    k).dvd_of_dvd_mul_right (hgcd ▸ Nat.dvd_gcd hkn (dvd_mul_of_dvd_left (pow_dvd_pow p hkN) B))),
   fun hka ↦ (pow_dvd_pow p hka).trans ((dvd_mul_right _ _).trans (hgcd ▸ Nat.gcd_dvd_left _ _))⟩

private lemma ramanujanSum_prime_pow_eq_primePowRam {p N B n a b k : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime p B) (hkN : k ≤ N) (hgcd : Nat.gcd n (p ^ N * B) = p ^ a * b)
    (hb : b ∣ B) : (PaperLib.Nat.ramanujanSum (p ^ k) n : ℝ) = primePowRam p k a := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [primePowRam, PaperLib.Nat.ramanujanSum_one_left]
  · simp only [Nat.ramanujanSum_prime_pow_eq hp (Nat.pos_of_ne_zero hk0), primePowRam, hk0,
      ↓reduceIte, pow_dvd_iff_le_of_gcd_eq (k := k) hp hcop hkN hgcd hb,
      pow_dvd_iff_le_of_gcd_eq (k := k - 1) hp hcop (by omega) hgcd hb]
    split_ifs <;> push_cast <;> rfl

private lemma divisors_p4q2_sum_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (g : ℕ → ℝ) : (∑ d ∈ (p ^ 4 * q ^ 2).divisors, g d) =
      ∑ α ∈ Finset.range 5, ∑ β ∈ Finset.range 3, g (p ^ (4 - α) * q ^ (2 - β)) := by
  symm; rw [← Finset.sum_product' (f := fun α β ↦ g (p ^ (4 - α) * q ^ (2 - β)))]
  refine Finset.sum_bij (fun x _ ↦ p ^ (4 - x.1) * q ^ (2 - x.2)) (fun _ _ ↦ Nat.mem_divisors.mpr
      ⟨mul_dvd_mul (pow_dvd_pow p (Nat.sub_le _ _)) (pow_dvd_pow q (Nat.sub_le _ _)),
       mul_ne_zero (pow_ne_zero 4 hp.ne_zero) (pow_ne_zero 2 hq.ne_zero)⟩)
    (fun x₁ hx₁ x₂ hx₂ heq ↦ by
      simp only [Finset.mem_product, Finset.mem_range] at hx₁ hx₂
      have := pow_mul_pow_inj hp hq hpq heq; exact Prod.ext (by omega) (by omega))
    (fun d hd ↦ by
      obtain ⟨α, hα, β, hβ, hEq⟩ := eq_pow_mul_pow_of_dvd_p4q2 hp hq (Nat.mem_divisors.mp hd).1
      exact ⟨(α, β), Finset.mem_product.mpr ⟨hα, hβ⟩, hEq.symm⟩) fun _ _ ↦ rfl

private lemma dftReal_stratumSum_eq {p q α' β' : ℕ} [NeZero (p ^ 4 * q ^ 2)] (c : ℕ → ℕ → ℝ)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hα' : α' ≤ 4) (hβ' : β' ≤ 2)
    {z : ZMod (p ^ 4 * q ^ 2)}
    (hz : z ∈ ZMod.gcdStratum (p ^ 4 * q ^ 2) (p ^ (4 - α') * q ^ (2 - β'))) :
    ZMod.dftReal (p ^ 4 * q ^ 2) (∑ α ∈ Finset.range 5, ∑ β ∈ Finset.range 3, c α β •
      ZMod.setRealWeight (ZMod.gcdStratum (p ^ 4 * q ^ 2) (p ^ (4 - α) * q ^ (2 - β)))) z =
      ∑ α ∈ Finset.range 5, ∑ β ∈ Finset.range 3,
        c α β * (primePowRam p α (4 - α') * primePowRam q β (2 - β')) := by
  rw [ZMod.dftReal_eq_sum_divisors_ramanujanSum _ (isStepFun_stratumSum c) z,
    divisors_p4q2_sum_eq hp hq hpq]
  refine Finset.sum_congr rfl fun α hα ↦ Finset.sum_congr rfl fun β hβ ↦ ?_
  have hα_le := mem_range_le hα; have hβ_le := mem_range_le hβ
  have hdiv := div_p4q2_pow_mul_pow hp hq (α := 4 - α) (β := 2 - β) (by omega) (by omega)
  rw [Nat.sub_sub_self hα_le, Nat.sub_sub_self hβ_le] at hdiv
  have hgcd_p := ZMod.mem_gcdStratum_iff.mp hz
  have hgcd_q : Nat.gcd z.val (q ^ 2 * p ^ 4) = q ^ (2 - β') * p ^ (4 - α') := by
    simpa only [mul_comm] using hgcd_p
  have hb (N : ℕ) : PaperLib.Nat.ramanujanSum N z.val = ZMod.intRamanujanSum N (z.val : ℤ) := by
    rw [PaperLib.Nat.ramanujanSum_def, ZMod.intRamanujanSum_def, Int.gcd_natCast_natCast,
      Nat.gcd_comm]
  rw [stratumSum_apply_stratum c hp hq hpq hα_le hβ_le cast_pow_mul_pow_mem, hdiv, hb,
    ZMod.intRamanujanSum_mul_of_coprime (coprime_pow_of_prime_ne hp hq hpq α β), ← hb, ← hb,
    Int.cast_mul, ramanujanSum_prime_pow_eq_primePowRam hp (((Nat.coprime_primes hp hq).mpr
      hpq).pow_right 2) (k := α) hα_le hgcd_p (pow_dvd_pow q (by omega)),
    ramanujanSum_prime_pow_eq_primePowRam hq (((Nat.coprime_primes hq hp).mpr
      hpq.symm).pow_right 4) (k := β) (a := 2 - β') hβ_le hgcd_q (pow_dvd_pow p (by omega))]

/-- **Fourier eigenfunction identity for `counterF`**: $\widehat{f} = p^2 q \cdot f$. -/
theorem dftReal_counterF_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    let _ : NeZero (p ^ 4 * q ^ 2) :=
      ⟨mul_ne_zero (pow_ne_zero 4 hp.ne_zero) (pow_ne_zero 2 hq.ne_zero)⟩
    ZMod.dftReal (p ^ 4 * q ^ 2) (counterF p q) = ((p : ℝ) ^ 2 * (q : ℝ)) • counterF p q := by
  intro _
  ext z; obtain ⟨α', hα', β', hβ', hz⟩ := mem_gcdStratum_exists_pair hp hq z
  rw [counterF_def, dftReal_stratumSum_eq _ hp hq hpq (mem_range_le hα') (mem_range_le hβ') hz,
    ← counterF_def, Pi.smul_apply, smul_eq_mul,
    counterF_apply_stratum hp hq hpq (mem_range_le hα') (mem_range_le hβ') hz]
  have := (prime_pos_real hp).ne'; have := (prime_pos_real hq).ne'
  have := (prime_sub_one_pos_real hq).ne'
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  fin_cases hα' <;> fin_cases hβ' <;>
    (simp only [primePowRam]; norm_num; simp only [counterFCoeff_def]; field_simp; ring)

/-- **Fourier eigenfunction identity for `counterG`**: $\widehat{g} = p^2 q \cdot g$. -/
theorem dftReal_counterG_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    let _ : NeZero (p ^ 4 * q ^ 2) :=
      ⟨mul_ne_zero (pow_ne_zero 4 hp.ne_zero) (pow_ne_zero 2 hq.ne_zero)⟩
    ZMod.dftReal (p ^ 4 * q ^ 2) (counterG p q) = ((p : ℝ) ^ 2 * (q : ℝ)) • counterG p q := by
  intro _
  ext z; obtain ⟨α', hα', β', hβ', hz⟩ := mem_gcdStratum_exists_pair hp hq z
  rw [counterG_def, dftReal_stratumSum_eq _ hp hq hpq.ne (mem_range_le hα') (mem_range_le hβ') hz,
    ← counterG_def, Pi.smul_apply, smul_eq_mul,
    counterG_apply_stratum hp hq hpq.ne (mem_range_le hα') (mem_range_le hβ') hz]
  have := (prime_pos_real hp).ne'; have := (prime_pos_real hq).ne'
  set d : ℝ := 2 * (p : ℝ) * (q : ℝ) - (p : ℝ) ^ 2 - (q : ℝ)
  have hd0 : d ≠ 0 := (denom_counterG_pos hp hpq).ne'
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  fin_cases hα' <;> fin_cases hβ' <;>
    (simp only [primePowRam]; norm_num; simp only [counterGCoeff_def]
     simp_rw [show 2 * (p : ℝ) * (q : ℝ) - (p : ℝ) ^ 2 - (q : ℝ) = d from rfl]
     field_simp; simp only [d]; ring)

/-- `(counterF p q, counterG p q)` is a functional pd-tiling of $\mathbb{Z}/(p^4 q^2)\mathbb{Z}$
whenever $p < q < p^2$ are primes. -/
theorem isFunctionalPdTiling_counterF_counterG {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hqp2 : q < p ^ 2) :
    let _ : NeZero (p ^ 4 * q ^ 2) :=
      ⟨mul_ne_zero (pow_ne_zero 4 hp.ne_zero) (pow_ne_zero 2 hq.ne_zero)⟩
    IsFunctionalPdTiling (p ^ 4 * q ^ 2) (counterF p q) (counterG p q) := by
  intro _
  rw [isFunctionalPdTiling_iff_dft_mul]
  have hdft {f : ZMod (p ^ 4 * q ^ 2) → ℝ} (hf : ZMod.IsStepFun _ f)
      (heig : ZMod.dftReal _ f = ((p : ℝ) ^ 2 * q) • f) (ξ) :
      ZMod.dft (Complex.ofReal ∘ f) ξ = (((p : ℝ) ^ 2 * q * f ξ : ℝ) : ℂ) := by
    rw [ZMod.dft_of_isStepFun_eq_ofReal_dftReal _ hf ξ, heig, Pi.smul_apply, smul_eq_mul]
  have hF := hdft (isStepFun_counterF p q) (dftReal_counterF_eq hp hq hpq.ne)
  have hG := hdft (isStepFun_counterG p q) (dftReal_counterG_eq hp hq hpq)
  refine ⟨⟨counterF_zero_eq_one hp hq hpq.ne, counterF_nonneg hp hq hpq hqp2, fun ξ ↦ by
      rw [hF, isNonnegReal_ofReal_iff]
      exact mul_nonneg (by positivity) (counterF_nonneg hp hq hpq hqp2 ξ)⟩,
    ⟨counterG_zero_eq_one hp hq hpq.ne, counterG_nonneg hp hq hpq, fun ξ ↦ by
      rw [hG, isNonnegReal_ofReal_iff]
      exact mul_nonneg (by positivity) (counterG_nonneg hp hq hpq ξ)⟩, fun ξ ↦ ?_⟩
  rw [hF, hG, ← Complex.ofReal_mul]; by_cases hξ : ξ = 0
  · subst hξ; rw [counterF_zero_eq_one hp hq hpq.ne, counterG_zero_eq_one hp hq hpq.ne,
      ite_eq_left_iff.mpr (absurd rfl)]; push_cast; ring
  · rw [ite_eq_right_iff.mpr (absurd · hξ)]
    rcases counterF_disjoint_support hp hq hpq.ne hξ with h | h <;>
      simp only [h, zero_mul, mul_zero, Complex.ofReal_zero]

/-! ### Section 4.2.3: Cyclotomic Divisors, `(T1)`, Failure of `(T2)`, and Main Theorem -/

private lemma cyclotomic_real_dvd_p4q2_stratum {p q α β : ℕ} [NeZero (p ^ 4 * q ^ 2)]
    {f : ZMod (p ^ 4 * q ^ 2) → ℝ} (hf : ZMod.IsStepFun _ f) (hp : p.Prime) (hq : q.Prime)
    (heig : ZMod.dftReal _ f = ((p : ℝ) ^ 2 * q) • f) (hα : α ≤ 4) (hβ : β ≤ 2) :
    Polynomial.cyclotomic (p ^ α * q ^ β) ℝ ∣ ZMod.realMaskPoly (p ^ 4 * q ^ 2) f ↔
      f ((p ^ (4 - α) * q ^ (2 - β) : ℕ) : ZMod (p ^ 4 * q ^ 2)) = 0 := by
  have hc : (p : ℝ) ^ 2 * q ≠ 0 := by have := hp.pos; have := hq.pos; positivity
  rw [ZMod.cyclotomic_real_dvd_realMaskPoly_iff_dft_eq_zero (mul_dvd_mul (pow_dvd_pow p hα)
    (pow_dvd_pow q hβ)) (mul_ne_zero (pow_ne_zero α hp.ne_zero) (pow_ne_zero β hq.ne_zero)),
    div_p4q2_pow_mul_pow hp hq hα hβ]
  simp only [ZMod.dft_of_isStepFun_eq_ofReal_dftReal f hf, heig, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_eq_zero, mul_eq_zero, hc, false_or]
  exact ⟨fun h ↦ h _ cast_pow_mul_pow_mem, fun hval _ hξ ↦ (ZMod.isStepFun_iff.mp hf
    ((ZMod.mem_gcdStratum_iff.mp hξ).trans (ZMod.mem_gcdStratum_iff.mp
      cast_pow_mul_pow_mem).symm)).trans hval⟩

/-- Cyclotomic divisibility for `counterF`: for $\alpha \le 4, \beta \le 2$,
$\Phi_{p^\alpha q^\beta}(X) \mid F(X)$ iff `counterFCoeff p q α β = 0`. -/
theorem cyclotomic_real_dvd_counterF_iff {p q α β : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hα : α ≤ 4) (hβ : β ≤ 2) :
    let _ : NeZero (p ^ 4 * q ^ 2) :=
      ⟨mul_ne_zero (pow_ne_zero 4 hp.ne_zero) (pow_ne_zero 2 hq.ne_zero)⟩
    Polynomial.cyclotomic (p ^ α * q ^ β) ℝ ∣
        ZMod.realMaskPoly (p ^ 4 * q ^ 2) (counterF p q) ↔ counterFCoeff p q α β = 0 := by
  intro _
  exact (cyclotomic_real_dvd_p4q2_stratum (isStepFun_counterF p q) hp hq
    (dftReal_counterF_eq hp hq hpq) hα hβ).trans <| by
    rw [counterF_apply_stratum hp hq hpq hα hβ cast_pow_mul_pow_mem]

/-- Cyclotomic divisibility for `counterG`: for $\alpha \le 4, \beta \le 2$,
$\Phi_{p^\alpha q^\beta}(X) \mid G(X)$ iff `counterGCoeff p q α β = 0`. -/
theorem cyclotomic_real_dvd_counterG_iff {p q α β : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hα : α ≤ 4) (hβ : β ≤ 2) :
    let _ : NeZero (p ^ 4 * q ^ 2) :=
      ⟨mul_ne_zero (pow_ne_zero 4 hp.ne_zero) (pow_ne_zero 2 hq.ne_zero)⟩
    Polynomial.cyclotomic (p ^ α * q ^ β) ℝ ∣
        ZMod.realMaskPoly (p ^ 4 * q ^ 2) (counterG p q) ↔ counterGCoeff p q α β = 0 := by
  intro _
  exact (cyclotomic_real_dvd_p4q2_stratum (isStepFun_counterG p q) hp hq
    (dftReal_counterG_eq hp hq hpq) hα hβ).trans <| by
    rw [counterG_apply_stratum hp hq hpq.ne hα hβ cast_pow_mul_pow_mem]

private lemma isPrimePow_dvd_p4q2_cases {p q s : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hsM : s ∣ p ^ 4 * q ^ 2) (hs_pp : IsPrimePow s) :
    s = p ∨ s = p ^ 2 ∨ s = p ^ 3 ∨ s = p ^ 4 ∨ s = q ∨ s = q ^ 2 := by
  obtain ⟨r, k, hr, hk, rfl⟩ := (isPrimePow_nat_iff s).mp hs_pp
  rcases hr.dvd_mul.mp ((dvd_pow_self r hk.ne').trans hsM) with hrp | hrq
  · rw [← (hp.dvd_iff_eq hr.ne_one).mp (hr.dvd_of_dvd_pow hrp)] at hsM ⊢
    have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
      ((coprime_pow_of_prime_ne hp hq hpq k 2).dvd_of_dvd_mul_right hsM)
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl <;> simp
  · rw [← (hq.dvd_iff_eq hr.ne_one).mp (hr.dvd_of_dvd_pow hrq)] at hsM ⊢
    have := (Nat.pow_dvd_pow_iff_le_right hq.one_lt).mp ((coprime_pow_of_prime_ne hq hp hpq.symm
      k 4).dvd_of_dvd_mul_right (by simpa [mul_comm] using hsM))
    rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl <;> simp

private lemma realPrimePowDivisors_p4q2_eq {p q : ℕ} [NeZero (p ^ 4 * q ^ 2)]
    {f : ZMod (p ^ 4 * q ^ 2) → ℝ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (S B : Finset ℕ)
    (hcov : ({p, p ^ 2, p ^ 3, p ^ 4, q, q ^ 2} : Finset ℕ) ⊆ S ∪ B)
    (hsub : S ⊆ {p, p ^ 2, p ^ 3, p ^ 4, q, q ^ 2})
    (hS : ∀ s ∈ S, Polynomial.cyclotomic s ℝ ∣ ZMod.realMaskPoly (p ^ 4 * q ^ 2) f)
    (hB : ∀ s ∈ B, ¬ Polynomial.cyclotomic s ℝ ∣ ZMod.realMaskPoly (p ^ 4 * q ^ 2) f) :
    realPrimePowCyclotomicDivisors (p ^ 4 * q ^ 2) f = S := by
  ext s; rw [mem_realPrimePowCyclotomicDivisors_iff]
  refine ⟨fun ⟨hsM, hpp, hd⟩ ↦ (Finset.mem_union.mp <| hcov (by
      rcases isPrimePow_dvd_p4q2_cases hp hq hpq hsM hpp with
        rfl | rfl | rfl | rfl | rfl | rfl <;> simp)).resolve_right (fun hsB ↦ hB s hsB hd),
    fun hs ↦ ?_⟩
  rcases (by simpa using hsub hs : s = p ∨ s = p ^ 2 ∨ s = p ^ 3 ∨ s = p ^ 4 ∨ s = q ∨
      s = q ^ 2) with rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, hS _ hs⟩ <;> first
    | exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _ | exact dvd_mul_left _ _
    | exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by decide)) _ | exact hp.isPrimePow
    | exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _ | exact hq.isPrimePow
    | exact hp.isPrimePow.pow (by decide) | exact hq.isPrimePow.pow (by decide)

/-- The prime-power cyclotomic divisor set of `counterF p q` is $S_F = \{p, p^4, q\}$. -/
theorem realPrimePowCyclotomicDivisors_counterF {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hqp2 : q < p ^ 2) :
    let _ : NeZero (p ^ 4 * q ^ 2) :=
      ⟨mul_ne_zero (pow_ne_zero 4 hp.ne_zero) (pow_ne_zero 2 hq.ne_zero)⟩
    realPrimePowCyclotomicDivisors (p ^ 4 * q ^ 2) (counterF p q) = {p, p ^ 4, q} := by
  intro _
  rcases counterF_pos_facts hp hq hpq hqp2 with ⟨_, _, _, _, _, _⟩
  have hd (α β) (hα : α ≤ 4 := by decide) (hβ : β ≤ 2 := by decide) :=
    cyclotomic_real_dvd_counterF_iff (p := p) (q := q) hp hq hpq.ne hα hβ
  refine realPrimePowDivisors_p4q2_eq hp hq hpq.ne {p, p ^ 4, q} {p ^ 2, p ^ 3, q ^ 2}
    (by simp [Finset.insert_subset_iff]) (by simp [Finset.insert_subset_iff])
    (fun _ hs ↦ by rcases (by simpa using hs) with rfl | rfl | rfl <;>
      [simpa using (hd 1 0).mpr rfl; simpa using (hd 4 0).mpr rfl; simpa using (hd 0 1).mpr rfl])
    (fun _ hs ↦ by rcases (by simpa using hs) with rfl | rfl | rfl <;>
      [simpa using mt (hd 2 0).mp (ne_of_gt (by simp only [counterFCoeff_def]; positivity));
       simpa using mt (hd 3 0).mp (ne_of_gt (by simp only [counterFCoeff_def]; positivity));
       simpa using mt (hd 0 2).mp (ne_of_gt (by simp only [counterFCoeff_def]; positivity))])

/-- The prime-power cyclotomic divisor set of `counterG p q` is $S_G = \{p^2, p^3, q^2\}$. -/
theorem realPrimePowCyclotomicDivisors_counterG {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) :
    let _ : NeZero (p ^ 4 * q ^ 2) :=
      ⟨mul_ne_zero (pow_ne_zero 4 hp.ne_zero) (pow_ne_zero 2 hq.ne_zero)⟩
    realPrimePowCyclotomicDivisors (p ^ 4 * q ^ 2) (counterG p q) = {p ^ 2, p ^ 3, q ^ 2} := by
  intro _
  have := prime_pos_real hp; have := prime_pos_real hq; have := prime_sub_one_pos_real hp
  have : (0 : ℝ) < q - p := sub_pos.mpr (by exact_mod_cast hpq); have := denom_counterG_pos hp hpq
  have hd (α β) (hα : α ≤ 4 := by decide) (hβ : β ≤ 2 := by decide) :=
    cyclotomic_real_dvd_counterG_iff (p := p) (q := q) hp hq hpq hα hβ
  refine realPrimePowDivisors_p4q2_eq hp hq hpq.ne {p ^ 2, p ^ 3, q ^ 2} {p, p ^ 4, q}
    (by simp [Finset.insert_subset_iff]) (by simp [Finset.insert_subset_iff])
    (fun _ hs ↦ by rcases (by simpa using hs) with rfl | rfl | rfl <;>
      [simpa using (hd 2 0).mpr rfl; simpa using (hd 3 0).mpr rfl; simpa using (hd 0 2).mpr rfl])
    (fun _ hs ↦ by rcases (by simpa using hs) with rfl | rfl | rfl <;>
      [simpa using mt (hd 1 0).mp (ne_of_gt (by simp only [counterGCoeff_def]; positivity));
       simpa using mt (hd 4 0).mp (ne_of_gt (by simp only [counterGCoeff_def]; positivity));
       simpa using mt (hd 0 1).mp (ne_of_gt (by simp only [counterGCoeff_def]; positivity))])

private lemma totalWeight_of_eigenfunction {p q : ℕ} [NeZero (p ^ 4 * q ^ 2)]
    {f : ZMod (p ^ 4 * q ^ 2) → ℝ} (hf : ZMod.IsStepFun _ f) (hf0 : f 0 = 1)
    (heig : ZMod.dftReal (p ^ 4 * q ^ 2) f = ((p : ℝ) ^ 2 * q) • f) :
    totalWeight (p ^ 4 * q ^ 2) f = (p : ℝ) ^ 2 * q := Complex.ofReal_injective <| by
  have h := (totalWeight_eq_eval_one_and_dft_zero f).2.2
  rwa [← totalWeight_eq_sum, ZMod.dft_of_isStepFun_eq_ofReal_dftReal _ hf 0, heig, Pi.smul_apply,
    smul_eq_mul, hf0, mul_one] at h

/-- Total weight of `counterF p q` is $F(1) = p^2 q$. -/
theorem totalWeight_counterF_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    let _ : NeZero (p ^ 4 * q ^ 2) :=
      ⟨mul_ne_zero (pow_ne_zero 4 hp.ne_zero) (pow_ne_zero 2 hq.ne_zero)⟩
    totalWeight (p ^ 4 * q ^ 2) (counterF p q) = (p : ℝ) ^ 2 * (q : ℝ) := by
  intro _
  exact totalWeight_of_eigenfunction (isStepFun_counterF p q) (counterF_zero_eq_one hp hq hpq)
    (dftReal_counterF_eq hp hq hpq)

/-- Total weight of `counterG p q` is $G(1) = p^2 q$. -/
theorem totalWeight_counterG_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    let _ : NeZero (p ^ 4 * q ^ 2) :=
      ⟨mul_ne_zero (pow_ne_zero 4 hp.ne_zero) (pow_ne_zero 2 hq.ne_zero)⟩
    totalWeight (p ^ 4 * q ^ 2) (counterG p q) = (p : ℝ) ^ 2 * (q : ℝ) := by
  intro _
  exact totalWeight_of_eigenfunction (isStepFun_counterG p q) (counterG_zero_eq_one hp hq hpq.ne)
    (dftReal_counterG_eq hp hq hpq)

private lemma prod_three_minFac {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∏ s ∈ ({a, b, c} : Finset ℕ), (s.minFac : ℝ) = a.minFac * b.minFac * c.minFac := by
  rw [Finset.prod_insert (by simp [hab, hac]), Finset.prod_insert (by simp [hbc]),
    Finset.prod_singleton]; ring

/-- `counterF p q` satisfies the Coven–Meyerowitz condition `(T1)`. -/
theorem realSatisfiesT1_counterF {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hqp2 : q < p ^ 2) :
    let _ : NeZero (p ^ 4 * q ^ 2) :=
      ⟨mul_ne_zero (pow_ne_zero 4 hp.ne_zero) (pow_ne_zero 2 hq.ne_zero)⟩
    RealSatisfiesT1 (p ^ 4 * q ^ 2) (counterF p q) := by
  intro _
  rw [realSatisfiesT1_iff_totalWeight_eq_prod_minFac, totalWeight_counterF_eq hp hq hpq.ne,
    realPrimePowCyclotomicDivisors_counterF hp hq hpq hqp2,
    prod_three_minFac (by have := hp.two_le; nlinarith) hpq.ne (fun h ↦ hpq.ne'
      ((hq.dvd_iff_eq hp.ne_one).mp (h ▸ dvd_pow_self p (by decide)))),
    hp.minFac_eq, hp.pow_minFac (by decide), hq.minFac_eq]; ring

/-- `counterG p q` satisfies the Coven–Meyerowitz condition `(T1)`. -/
theorem realSatisfiesT1_counterG {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    let _ : NeZero (p ^ 4 * q ^ 2) :=
      ⟨mul_ne_zero (pow_ne_zero 4 hp.ne_zero) (pow_ne_zero 2 hq.ne_zero)⟩
    RealSatisfiesT1 (p ^ 4 * q ^ 2) (counterG p q) := by
  intro _
  rw [realSatisfiesT1_iff_totalWeight_eq_prod_minFac, totalWeight_counterG_eq hp hq hpq,
    realPrimePowCyclotomicDivisors_counterG hp hq hpq, prod_three_minFac
      (by have := hp.two_le; nlinarith) (by nlinarith) (fun h ↦ hpq.ne'
        ((hq.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow (h ▸ dvd_pow_self p (by decide))))),
    hp.pow_minFac (by decide), hp.pow_minFac (by decide), hq.pow_minFac (by decide)]; ring

/-- $\Phi_{pq}(X)$ does not divide the real mask polynomial of `counterF p q`. -/
theorem not_cyclotomic_pq_dvd_counterF {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    let _ : NeZero (p ^ 4 * q ^ 2) :=
      ⟨mul_ne_zero (pow_ne_zero 4 hp.ne_zero) (pow_ne_zero 2 hq.ne_zero)⟩
    ¬ Polynomial.cyclotomic (p * q) ℝ ∣ ZMod.realMaskPoly (p ^ 4 * q ^ 2) (counterF p q) := by
  intro _
  have := prime_sub_one_pos_real hq
  simpa using (cyclotomic_real_dvd_counterF_iff (α := 1) (β := 1) hp hq hpq.ne (by decide)
    (by decide)).not.mpr (ne_of_gt <| by simp only [counterFCoeff_def]; positivity)

/-- $\Phi_{p^2 q^2}(X)$ does not divide the real mask polynomial of `counterG p q`. -/
theorem not_cyclotomic_p2q2_dvd_counterG {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    let _ : NeZero (p ^ 4 * q ^ 2) :=
      ⟨mul_ne_zero (pow_ne_zero 4 hp.ne_zero) (pow_ne_zero 2 hq.ne_zero)⟩
    ¬ Polynomial.cyclotomic (p ^ 2 * q ^ 2) ℝ ∣
      ZMod.realMaskPoly (p ^ 4 * q ^ 2) (counterG p q) := by
  intro _
  have := denom_counterG_pos hp hpq
  exact (cyclotomic_real_dvd_counterG_iff (α := 2) (β := 2) hp hq hpq (by decide)
    (by decide)).not.mpr (ne_of_gt <| by simp only [counterGCoeff_def]; positivity)

private lemma not_realSatisfiesT2_of_pair {M a b : ℕ} [NeZero M] {f : ZMod M → ℝ}
    (ha : a ∈ realPrimePowCyclotomicDivisors M f) (hb : b ∈ realPrimePowCyclotomicDivisors M f)
    (hcop : Nat.Coprime a b) (hne : a ≠ b)
    (hndvd : ¬ Polynomial.cyclotomic (a * b) ℝ ∣ ZMod.realMaskPoly M f) :
    ¬ RealSatisfiesT2 M f := fun hT2 ↦ hndvd <| by
  rw [realSatisfiesT2_iff] at hT2
  have hp : (({a, b} : Finset ℕ) : Set ℕ).Pairwise Nat.Coprime := by
    rw [Finset.coe_insert, Finset.coe_singleton, Set.pairwise_pair]
    exact fun _ ↦ ⟨hcop, hcop.symm⟩
  simpa [Finset.prod_pair hne] using hT2 {a, b} (by simp [Finset.insert_subset_iff, ha, hb])
    hp ⟨a, by simp⟩

/-- `counterF p q` violates the Coven–Meyerowitz condition `(T2)`. -/
theorem not_realSatisfiesT2_counterF {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hqp2 : q < p ^ 2) :
    let _ : NeZero (p ^ 4 * q ^ 2) :=
      ⟨mul_ne_zero (pow_ne_zero 4 hp.ne_zero) (pow_ne_zero 2 hq.ne_zero)⟩
    ¬ RealSatisfiesT2 (p ^ 4 * q ^ 2) (counterF p q) := by
  intro _
  have hS := realPrimePowCyclotomicDivisors_counterF hp hq hpq hqp2
  exact not_realSatisfiesT2_of_pair (by rw [hS]; simp) (by rw [hS]; simp)
    ((Nat.coprime_primes hp hq).mpr hpq.ne) hpq.ne (not_cyclotomic_pq_dvd_counterF hp hq hpq)

/-- `counterG p q` violates the Coven–Meyerowitz condition `(T2)`. -/
theorem not_realSatisfiesT2_counterG {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    let _ : NeZero (p ^ 4 * q ^ 2) :=
      ⟨mul_ne_zero (pow_ne_zero 4 hp.ne_zero) (pow_ne_zero 2 hq.ne_zero)⟩
    ¬ RealSatisfiesT2 (p ^ 4 * q ^ 2) (counterG p q) := by
  intro _
  have hS := realPrimePowCyclotomicDivisors_counterG hp hq hpq
  exact not_realSatisfiesT2_of_pair (by rw [hS]; simp) (by rw [hS]; simp)
    (coprime_pow_of_prime_ne hp hq hpq.ne 2 2) (by nlinarith)
    (not_cyclotomic_p2q2_dvd_counterG hp hq hpq)

/-- **Theorem `\label{main}`**: for every pair of primes $p < q < p^2$ and $M = p^4 q^2$,
there exists a functional pd-tiling $(f, g)$ of $\mathbb{Z}/M\mathbb{Z}$ by step functions both
satisfying `(T1)`, such that neither $F$ nor $G$ satisfies `(T2)`. -/
theorem main_theorem {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hqp2 : q < p ^ 2) :
    let _ : NeZero (p ^ 4 * q ^ 2) :=
      ⟨mul_ne_zero (pow_ne_zero 4 hp.ne_zero) (pow_ne_zero 2 hq.ne_zero)⟩
    ∃ f g : ZMod (p ^ 4 * q ^ 2) → ℝ, IsFunctionalPdTiling (p ^ 4 * q ^ 2) f g ∧
      ZMod.IsStepFun (p ^ 4 * q ^ 2) f ∧ ZMod.IsStepFun (p ^ 4 * q ^ 2) g ∧
      RealSatisfiesT1 (p ^ 4 * q ^ 2) f ∧ RealSatisfiesT1 (p ^ 4 * q ^ 2) g ∧
      ¬ RealSatisfiesT2 (p ^ 4 * q ^ 2) f ∧ ¬ RealSatisfiesT2 (p ^ 4 * q ^ 2) g := by
  intro _
  exact ⟨counterF p q, counterG p q, isFunctionalPdTiling_counterF_counterG hp hq hpq hqp2,
    isStepFun_counterF p q, isStepFun_counterG p q, realSatisfiesT1_counterF hp hq hpq hqp2,
    realSatisfiesT1_counterG hp hq hpq, not_realSatisfiesT2_counterF hp hq hpq hqp2,
    not_realSatisfiesT2_counterG hp hq hpq⟩

/-- Non-vacuity witness for $p < q < p^2$: $(p, q) = (2, 3)$. -/
theorem exists_primes_lt_sq : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < p ^ 2 :=
  ⟨2, 3, Nat.prime_two, Nat.prime_three, by decide, by decide⟩

/-- **Negative solution to Problem `\label{prob3}`**: there exists a functional pd-tiling
$(f, g)$ of step functions satisfying `(T1)` where `(T2)` fails for both $F$ and $G$. -/
theorem not_functionalPdTilingT2Problem : ¬ FunctionalPdTilingT2Problem := fun hProb ↦ by
  rw [functionalPdTilingT2Problem_def] at hProb
  obtain ⟨f, g, hpd, hf_s, hg_s, hfT1, hgT1, hfT2, _⟩ :=
    main_theorem Nat.prime_two Nat.prime_three (by decide) (by decide)
  exact hfT2 (hProb (2 ^ 4 * 3 ^ 2) f g hpd hf_s hg_s hfT1 hgT1).1

/-! ### Section 4.2.4: Non-Origination from Proper Tilings and Explicit Cuboid Checks -/

/-- Whenever $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ and $M$ has at most two prime factors,
`setAutoCorrAvg M A` satisfies `(T2)`. -/
theorem realSatisfiesT2_setAutoCorrAvg_of_isTiling {M : ℕ} [NeZero M] {A B : Finset (ZMod M)}
    (h : ZMod.IsTiling A B) (hM : M.primeFactors.card ≤ 2) :
    RealSatisfiesT2 M (setAutoCorrAvg M A) := by
  have hA := h.nonempty_left
  have hT2 := ZMod.satisfiesT2_iff.mp <| h.satisfiesT2_of_card_primeFactors_le_two <|
    (Finset.card_le_card fun r hr ↦ Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hr).1,
      (Nat.mem_primeFactors.mp hr).2.1.trans ⟨B.card, h.card_mul_card.symm⟩,
      NeZero.ne M⟩).trans hM
  rw [realSatisfiesT2_iff, realPrimePowCyclotomicDivisors_setAutoCorrAvg hA]
  exact fun S hS hcop hSne ↦ (cyclotomic_real_dvd_realMaskPoly_setAutoCorrAvg_iff
    (ZMod.prod_dvd_of_pairwise_coprime hcop fun _ hs ↦
      (ZMod.mem_primePowCyclotomicDivisors_iff.mp (hS hs)).1) (Finset.prod_ne_zero_iff.mpr fun _
      hs ↦ (ZMod.mem_primePowCyclotomicDivisors_iff.mp (hS hs)).2.1.ne_zero) hA).mpr
    (hT2 S hS hcop hSne)

private lemma primeFactors_pow_mul_pow {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (ha : a ≠ 0)
    (hb : b ≠ 0) : (p ^ a * q ^ b).primeFactors = {p, q} := by
  rw [Nat.primeFactors_mul (pow_ne_zero a hp.ne_zero) (pow_ne_zero b hq.ne_zero),
    Nat.primeFactors_prime_pow ha hp, Nat.primeFactors_prime_pow hb hq]; ext x; simp

private lemma card_primeFactors_p4q2_le_two {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (p ^ 4 * q ^ 2).primeFactors.card ≤ 2 := by
  rw [primeFactors_pow_mul_pow hp hq (by decide) (by decide)]; exact Finset.card_le_two

/-- `counterF p q` cannot equal `setAutoCorrAvg _ A` for any proper tiling $A \oplus B$. -/
theorem not_exists_isTiling_setAutoCorrAvg_counterF {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hqp2 : q < p ^ 2) :
    let _ : NeZero (p ^ 4 * q ^ 2) :=
      ⟨mul_ne_zero (pow_ne_zero 4 hp.ne_zero) (pow_ne_zero 2 hq.ne_zero)⟩
    ¬ ∃ A B : Finset (ZMod (p ^ 4 * q ^ 2)), ZMod.IsTiling A B ∧
      counterF p q = setAutoCorrAvg (p ^ 4 * q ^ 2) A := by
  intro _
  exact fun ⟨_, _, ht, hEq⟩ ↦ not_realSatisfiesT2_counterF hp hq hpq hqp2 (hEq ▸
    realSatisfiesT2_setAutoCorrAvg_of_isTiling ht (card_primeFactors_p4q2_le_two hp hq))

/-- `counterG p q` cannot equal `setAutoCorrAvg _ B` for any proper tiling $A \oplus B$. -/
theorem not_exists_isTiling_setAutoCorrAvg_counterG {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) :
    let _ : NeZero (p ^ 4 * q ^ 2) :=
      ⟨mul_ne_zero (pow_ne_zero 4 hp.ne_zero) (pow_ne_zero 2 hq.ne_zero)⟩
    ¬ ∃ A B : Finset (ZMod (p ^ 4 * q ^ 2)), ZMod.IsTiling A B ∧
      counterG p q = setAutoCorrAvg (p ^ 4 * q ^ 2) B := by
  intro _
  exact fun ⟨_, _, ht, hEq⟩ ↦ not_realSatisfiesT2_counterG hp hq hpq (hEq ▸
    realSatisfiesT2_setAutoCorrAvg_of_isTiling ht.symm (card_primeFactors_p4q2_le_two hp hq))

/-- **Non-origination from proper tilings (Section 1.3, L438)**: there do not exist sets
$A, B \subseteq \mathbb{Z}/(p^4 q^2)\mathbb{Z}$ with
$A \oplus B = \mathbb{Z}/(p^4 q^2)\mathbb{Z}$, `counterF p q = setAutoCorrAvg _ A`, and
`counterG p q = setAutoCorrAvg _ B`. -/
theorem not_exists_isTiling_setAutoCorrAvg_counterF_counterG {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p < q) (hqp2 : q < p ^ 2) :
    let _ : NeZero (p ^ 4 * q ^ 2) :=
      ⟨mul_ne_zero (pow_ne_zero 4 hp.ne_zero) (pow_ne_zero 2 hq.ne_zero)⟩
    ¬ ∃ A B : Finset (ZMod (p ^ 4 * q ^ 2)), ZMod.IsTiling A B ∧
      counterF p q = setAutoCorrAvg (p ^ 4 * q ^ 2) A ∧
      counterG p q = setAutoCorrAvg (p ^ 4 * q ^ 2) B := by
  intro _
  exact fun ⟨_, _, ht, hA, _⟩ ↦
    not_exists_isTiling_setAutoCorrAvg_counterF hp hq hpq hqp2 ⟨_, _, ht, hA⟩

/-- Explicit cuboid verification of $\Phi_M(X) \mid G(X)$ (Section 4.2, L896–899):
$\nu_M - \nu_{M/p} - \nu_{M/q} + \nu_{M/(pq)} = 0$. -/
theorem counterG_cuboid_eq_M {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    let _ : NeZero (p ^ 4 * q ^ 2) :=
      ⟨mul_ne_zero (pow_ne_zero 4 hp.ne_zero) (pow_ne_zero 2 hq.ne_zero)⟩
    (counterGCoeff p q 0 0 - counterGCoeff p q 1 0 -
      counterGCoeff p q 0 1 + counterGCoeff p q 1 1 = 0) ∧
      (Polynomial.cyclotomic (p ^ 4 * q ^ 2) ℝ ∣
          ZMod.realMaskPoly (p ^ 4 * q ^ 2) (counterG p q) ↔
        counterGCoeff p q 0 0 - counterGCoeff p q 1 0 -
          counterGCoeff p q 0 1 + counterGCoeff p q 1 1 = 0) := by
  intro _
  constructor
  · set d : ℝ := 2 * (p : ℝ) * (q : ℝ) - (p : ℝ) ^ 2 - (q : ℝ)
    have hd0 : d ≠ 0 := (denom_counterG_pos hp hpq).ne'
    simp only [counterGCoeff_def]
    simp_rw [show 2 * (p : ℝ) * (q : ℝ) - (p : ℝ) ^ 2 - (q : ℝ) = d from rfl]; field_simp
    simp only [d]; ring
  rw [cyclotomic_real_dvd_iff_two_prime_eval (isStepFun_counterG p q) dvd_rfl
    hp hq hpq.ne (primeFactors_pow_mul_pow hp hq (by decide) (by decide))]
  have hdiv (α β) (hα : α ≤ 4 := by decide) (hβ : β ≤ 2 := by decide) :
      counterG p q (((p ^ 4 * q ^ 2) / (p ^ α * q ^ β) : ℕ) : ZMod (p ^ 4 * q ^ 2)) =
        counterGCoeff p q α β := (div_p4q2_pow_mul_pow hp hq hα hβ).symm ▸
    counterG_apply_stratum hp hq hpq.ne hα hβ cast_pow_mul_pow_mem
  have h0 := hdiv 0 0; have h1 := hdiv 1 0; have h2 := hdiv 0 1; have h3 := hdiv 1 1
  simp only [pow_zero, pow_one, mul_one, one_mul, Nat.div_one, ZMod.natCast_self] at h0 h1 h2 h3
  simp only [ZMod.inducedRealWeight_self]; rw [h0, h1, h2, h3]

private lemma inducedRealWeight_div_p_eq_sum_range {p q : ℕ} [NeZero (p ^ 4 * q ^ 2)]
    (hp : p.Prime) (hq : q.Prime) (f : ZMod (p ^ 4 * q ^ 2) → ℝ) (z : ZMod (p ^ 3 * q ^ 2)) :
    ZMod.inducedRealWeight (p ^ 3 * q ^ 2) f z =
      ∑ k ∈ Finset.range p, f ((z.val + k * (p ^ 3 * q ^ 2) : ℕ) : ZMod (p ^ 4 * q ^ 2)) := by
  have hNpos : 0 < p ^ 3 * q ^ 2 := mul_pos (pow_pos hp.pos 3) (pow_pos hq.pos 2)
  have : NeZero (p ^ 3 * q ^ 2) := ⟨hNpos.ne'⟩
  have hlt {k} (hk : k ∈ Finset.range p) : z.val + k * (p ^ 3 * q ^ 2) < p ^ 4 * q ^ 2 := by
    nlinarith [Finset.mem_range.mp hk, ZMod.val_lt z]
  rw [ZMod.inducedRealWeight_apply]; symm
  refine Finset.sum_bij (fun k _ ↦ ((z.val + k * (p ^ 3 * q ^ 2) : ℕ) : ZMod (p ^ 4 * q ^ 2)))
    (fun _ hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [ZMod.val_natCast_of_lt (hlt hk)]; simp⟩)
    (fun _ hk₁ _ hk₂ heq ↦ Nat.eq_of_mul_eq_mul_right hNpos <| by
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt (hlt hk₁), ZMod.val_natCast_of_lt (hlt hk₂)] at hv; omega)
    (fun x hx ↦ ⟨x.val / (p ^ 3 * q ^ 2), Finset.mem_range.mpr (Nat.div_lt_of_lt_mul <| by
      nlinarith [ZMod.val_lt x]), by
      have hv := congrArg ZMod.val (Finset.mem_filter.mp hx).2
      rw [ZMod.val_natCast] at hv; rw [← hv, add_comm, mul_comm (x.val / _), Nat.div_add_mod,
        ZMod.natCast_zmod_val]⟩) fun _ _ ↦ rfl

private lemma coprime_one_add_mul_prime {p r : ℕ} (hp : p.Prime) (hr : p ∣ r) :
    Nat.Coprime (1 + r) p :=
  (hp.coprime_iff_not_dvd.mpr fun h ↦ hp.not_dvd_one ((Nat.dvd_add_left hr).mp h)).symm

private lemma counterF_inducedWeight_div_p_eq {p q d m α β : ℕ} [NeZero (p ^ 4 * q ^ 2)]
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hα : α ≤ 4) (hβ : β ≤ 2) (hd : 1 < d)
    (hN : p ^ 3 * q ^ 2 = d * m) (hm : m = p ^ (4 - α) * q ^ (2 - β)) (hdp : p ∣ d)
    (hdq : β = 0 ∨ q ∣ d) :
    ZMod.inducedRealWeight (p ^ 3 * q ^ 2) (counterF p q)
      (((p ^ 3 * q ^ 2) / d : ℕ) : ZMod (p ^ 3 * q ^ 2)) = (p : ℝ) * counterFCoeff p q α β := by
  have hM : p ^ 4 * q ^ 2 = m * (p ^ α * q ^ β) := by
    rw [hm, mul_mul_mul_comm, ← pow_add, ← pow_add, Nat.sub_add_cancel hα, Nat.sub_add_cancel hβ]
  have hcop (k : ℕ) : Nat.Coprime (1 + k * d) (p ^ α * q ^ β) :=
    ((coprime_one_add_mul_prime hp (dvd_mul_of_dvd_right hdp k)).pow_right α).mul_right <| by
      rcases hdq with rfl | hq'; · simp
      exact (coprime_one_add_mul_prime hq (dvd_mul_of_dvd_right hq' k)).pow_right β
  rw [inducedRealWeight_div_p_eq_sum_range hp hq, ZMod.val_natCast_of_lt (Nat.div_lt_self (mul_pos
    (pow_pos hp.pos 3) (pow_pos hq.pos 2)) hd), Nat.div_eq_of_eq_mul_right (by omega) hN,
    Finset.sum_congr rfl fun k _ ↦ counterF_apply_stratum hp hq hpq hα hβ (by
      rw [ZMod.mem_gcdStratum_iff, gcd_natCast_mod_eq, ← hm, show m + k * (p ^ 3 * q ^ 2) =
        m * (1 + k * d) by rw [hN]; ring, hM, Nat.gcd_mul_left, (hcop k).gcd_eq_one, mul_one]),
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma counterF_inducedWeight_div_p_q {p q : ℕ} [NeZero (p ^ 4 * q ^ 2)] (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) : ZMod.inducedRealWeight (p ^ 3 * q ^ 2) (counterF p q)
      (((p ^ 3 * q ^ 2) / q : ℕ) : ZMod (p ^ 3 * q ^ 2)) =
      (p.totient : ℝ) * counterFCoeff p q 1 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨qinv, hinv⟩ := ((ZMod.isUnit_iff_coprime q p).mpr
    ((Nat.coprime_primes hq hp).mpr hpq.symm)).exists_left_inv
  have hk₀ : (-qinv).val ∈ Finset.range p := Finset.mem_range.mpr (ZMod.val_lt _)
  have hq0 : p ∣ 1 + (-qinv).val * q := (ZMod.natCast_eq_zero_iff _ _).mp <| by
    push_cast; rw [ZMod.natCast_zmod_val]; linear_combination -hinv
  have hgcd (k : ℕ) : Nat.gcd (p ^ 3 * q + k * (p ^ 3 * q ^ 2)) (p ^ 4 * q ^ 2) =
      p ^ 3 * q * Nat.gcd (1 + k * q) p := by
    rw [show p ^ 3 * q + k * (p ^ 3 * q ^ 2) = p ^ 3 * q * (1 + k * q) by ring, show
      p ^ 4 * q ^ 2 = p ^ 3 * q * (p * q) by ring, Nat.gcd_mul_left,
      (coprime_one_add_mul_prime hq (dvd_mul_left q k)).symm.gcd_mul_right_cancel_right p]
  rw [inducedRealWeight_div_p_eq_sum_range hp hq, ZMod.val_natCast_of_lt (Nat.div_lt_self
      (mul_pos (pow_pos hp.pos 3) (pow_pos hq.pos 2)) hq.one_lt), Nat.div_eq_of_eq_mul_right
      hq.pos (show p ^ 3 * q ^ 2 = q * (p ^ 3 * q) by ring), ← Finset.add_sum_erase _ _ hk₀,
    (counterF_apply_stratum (α := 0) (β := 1) hp hq hpq (by decide) (by decide) (by
      rw [ZMod.mem_gcdStratum_iff, gcd_natCast_mod_eq, hgcd, Nat.gcd_eq_right hq0]; ring)).trans
      (by simp [counterFCoeff_def] : counterFCoeff p q 0 1 = 0), zero_add,
    Finset.sum_congr rfl fun k hk ↦ counterF_apply_stratum (α := 1) (β := 1) hp hq hpq (by decide)
      (by decide) (by
        have hk' := Finset.mem_erase.mp hk
        have hnd : ¬ p ∣ 1 + k * q := fun h ↦ hk'.1 <| (ZMod.val_natCast_of_lt
          (Finset.mem_range.mp hk'.2)).symm.trans <| congrArg ZMod.val <| by
            rw [← ZMod.natCast_eq_zero_iff] at h; push_cast at h
            exact show (k : ZMod p) = -qinv by linear_combination qinv * h - k * hinv
        rw [ZMod.mem_gcdStratum_iff, gcd_natCast_mod_eq, hgcd,
          (hp.coprime_iff_not_dvd.mpr hnd).symm.gcd_eq_one, mul_one]; simp),
    Finset.sum_const, Finset.card_erase_of_mem hk₀, Finset.card_range, ← Nat.totient_prime hp,
    nsmul_eq_mul]

/-- Explicit cuboid verification of $\Phi_{M/p}(X) \mid F(X)$ (Section 4.2, L900–906):
$c_M - \varphi(p) c_{M/(pq)} - p c_{M/p^2} + p c_{M/(p^2 q)} = 0$. -/
theorem counterF_cuboid_eq_M_div_p {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    let _ : NeZero (p ^ 4 * q ^ 2) :=
      ⟨mul_ne_zero (pow_ne_zero 4 hp.ne_zero) (pow_ne_zero 2 hq.ne_zero)⟩
    (counterFCoeff p q 0 0 - (p.totient : ℝ) * counterFCoeff p q 1 1 -
        (p : ℝ) * counterFCoeff p q 2 0 + (p : ℝ) * counterFCoeff p q 2 1 = 0) ∧
      (Polynomial.cyclotomic ((p ^ 4 * q ^ 2) / p) ℝ ∣
          ZMod.realMaskPoly (p ^ 4 * q ^ 2) (counterF p q) ↔
        counterFCoeff p q 0 0 - (p.totient : ℝ) * counterFCoeff p q 1 1 -
          (p : ℝ) * counterFCoeff p q 2 0 + (p : ℝ) * counterFCoeff p q 2 1 = 0) := by
  intro _
  have := (prime_pos_real hp).ne'; have := (prime_pos_real hq).ne'
  have := (prime_sub_one_pos_real hq).ne'
  refine ⟨by
    rw [Nat.totient_prime hp, Nat.cast_sub hp.pos, Nat.cast_one]
    simp only [counterFCoeff_def]; field_simp; ring, ?_⟩
  rw [show (p ^ 4 * q ^ 2) / p = p ^ 3 * q ^ 2 from Nat.div_eq_of_eq_mul_left hp.pos (by ring)]
  have : NeZero (p ^ 3 * q ^ 2) :=
    ⟨mul_ne_zero (pow_ne_zero 3 hp.ne_zero) (pow_ne_zero 2 hq.ne_zero)⟩
  rw [cyclotomic_real_dvd_iff_two_prime_eval (isStepFun_counterF p q) (mul_dvd_mul (pow_dvd_pow p
    (by decide)) dvd_rfl) hp hq hpq (primeFactors_pow_mul_pow hp hq (by decide) (by decide))]
  have hval0 : ZMod.inducedRealWeight (p ^ 3 * q ^ 2) (counterF p q) 0 =
      counterFCoeff p q 0 0 := by
    rw [inducedRealWeight_div_p_eq_sum_range hp hq, Finset.sum_eq_single 0 (fun k hk hk0 ↦ ?_)
      (fun h ↦ absurd (Finset.mem_range.mpr hp.pos) h)]
    · rw [ZMod.val_zero, zero_add, zero_mul, Nat.cast_zero, counterF_zero_eq_one hp hq hpq]
      simp [counterFCoeff_def]
    · have hc := (hp.coprime_iff_not_dvd.mpr <| Nat.not_dvd_of_pos_of_lt
        (Nat.pos_of_ne_zero hk0) (Finset.mem_range.mp hk)).symm
      exact (counterF_apply_stratum (α := 1) (β := 0) hp hq hpq (by decide) (by decide) (by
        rw [ZMod.mem_gcdStratum_iff, gcd_natCast_mod_eq, ZMod.val_zero, zero_add,
          show p ^ 4 * q ^ 2 = p ^ 3 * q ^ 2 * p by ring, mul_comm k _, Nat.gcd_mul_left,
          hc.gcd_eq_one, mul_one])).trans (by simp [counterFCoeff_def])
  have hvalp := counterF_inducedWeight_div_p_eq (d := p) (m := p ^ 2 * q ^ 2) (α := 2) (β := 0)
    hp hq hpq (by decide) (by decide) hp.one_lt (by ring) (by simp) dvd_rfl (Or.inl rfl)
  have hvalpq := counterF_inducedWeight_div_p_eq (d := p * q) (m := p ^ 2 * q) (α := 2) (β := 1)
    hp hq hpq (by decide) (by decide) (by nlinarith [hp.two_le, hq.two_le]) (by ring) (by simp)
    (dvd_mul_right p q) (Or.inr (dvd_mul_left q p))
  rw [hval0, hvalp, counterF_inducedWeight_div_p_q hp hq hpq, hvalpq, sub_right_comm]

end Papers.arxiv_2411_03854
