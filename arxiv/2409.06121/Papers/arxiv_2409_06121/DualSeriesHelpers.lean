module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aritram Dhar, Avi Mukhopadhyay, and Rishabh Sarma, "On new minimal excludants of overpartitions
related to some $q$-series of Ramanujan", arXiv:2409.06121, https://arxiv.org/abs/2409.06121.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2409_06121.QSeriesIdentities

public import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# Dual-Number Power Series Differentiation Machinery

Formal power series calculus over `DualNumber R` (`(DualNumber R)⟦X⟧`) for extracting first-order
derivatives `\partial/\partial z |_{z=1}` algebraically via the nilpotent element
`\varepsilon` (`\varepsilon^2 = 0`). Used in `DualSeriesIdentities` to evaluate the weighted
series `B(q)`, `C(q)`, and `D(q)` in Sections 3.4--3.5 of Aritram Dhar, Avi Mukhopadhyay, and
Rishabh Sarma (*"On new minimal excludants of overpartitions related to some $q$-series of
Ramanujan"*, `arXiv:2409.06121`).

## Main declarations

- `inlSeries`: canonical embedding `R⟦X⟧ →+* (DualNumber R)⟦X⟧`.
- `sndSeries`: `\varepsilon`-coefficient extraction `(DualNumber R)⟦X⟧ → R⟦X⟧`.
- `sndSeries_one_add_C_eps_pow_mul`: `\partial/\partial z |_{z=1} (z^k f(q)) = k f(q)`.
- `one_add_C_eps_qPochhammer`: first-order expansion of `((1 + \varepsilon) u; q)_n`.
- `sndSeries_tprod_one_add_C_eps_mul`: logarithmic derivative of `\prod_{i=0}^{\infty} (1 + z g_i)`.
- `two_mul_tri_ds`: arithmetic identity `2 * (n * (n + 1) / 2) = n * (n + 1)`.

## Source correspondence

- Sections 3.4--3.5 (`\partial/\partial z |_{z=1}` differentiation steps in `\label{thm:mexsum1}`
  and `\label{thm:mexsum2}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_06121

open PowerSeries (C X invOfUnit)
open scoped Finset PowerSeries PowerSeries.WithPiTopology

section DualSeries

variable {R : Type*} [CommRing R]

private local instance instTopologicalSpaceDualNumber [TopologicalSpace R] :
    TopologicalSpace (DualNumber R) :=
  inferInstanceAs (TopologicalSpace (R × R))

private local instance instT2SpaceDualNumber [TopologicalSpace R] [T2Space R] :
    T2Space (DualNumber R) :=
  inferInstanceAs (T2Space (R × R))

lemma two_mul_tri_ds (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))

lemma le_tri_ds (k : ℕ) : k ≤ k * (k + 1) / 2 := by
  have := two_mul_tri_ds k; rcases k with _ | _ <;> [simp; nlinarith]

lemma cc_qPochhammer_ds {A : Type*} [CommRing A] {a q : A⟦X⟧}
    (ha : PowerSeries.constantCoeff a = 0) (k : ℕ) :
    PowerSeries.constantCoeff (QAnalogue.qPochhammer a q k) = 1 := by
  rw [QAnalogue.qPochhammer_def, map_prod]
  exact Finset.prod_eq_one fun i _ ↦ by simp [ha]

lemma hasSum_of_X_pow_dvd_ds {A : Type*} [CommRing A] [TopologicalSpace A]
    {f : ℕ → A⟦X⟧} {g : A⟦X⟧} (B : ℕ → ℕ)
    (hsupp : ∀ d m, B d ≤ m → (X : A⟦X⟧) ^ (d + 1) ∣ f m)
    (heq : ∀ d, PowerSeries.coeff d (∑ m ∈ Finset.range (B d), f m) = PowerSeries.coeff d g) :
    HasSum f g := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro d; rw [← heq d, map_sum]
  exact hasSum_sum_of_ne_finset_zero fun m hm ↦ PowerSeries.X_pow_dvd_iff.mp
    (hsupp d m (Nat.le_of_not_lt (Finset.mem_range.not.mp hm))) d (Nat.lt_succ_self d)

lemma summable_of_X_pow_dvd_ds {A : Type*} [CommRing A] [TopologicalSpace A]
    {f : ℕ → A⟦X⟧} (hsupp : ∀ d, ∃ B, ∀ m, B ≤ m → (X : A⟦X⟧) ^ (d + 1) ∣ f m) :
    Summable f := by
  choose B hB using hsupp
  refine ⟨PowerSeries.mk fun d ↦ PowerSeries.coeff d (∑ m ∈ Finset.range (B d), f m), ?_⟩
  refine hasSum_of_X_pow_dvd_ds B hB fun d ↦ ?_
  rw [PowerSeries.coeff_mk]

lemma X_pow_dvd_sum_sub_ds {A : Type*} [CommRing A] [TopologicalSpace A] [T2Space A]
    {f : ℕ → A⟦X⟧} {g : A⟦X⟧} (hf : HasSum f g) {d B : ℕ}
    (hB : ∀ m, B ≤ m → (X : A⟦X⟧) ^ (d + 1) ∣ f m) :
    (X : A⟦X⟧) ^ (d + 1) ∣ (∑ m ∈ Finset.range B, f m) - g := by
  rw [PowerSeries.X_pow_dvd_iff]; intro e he; rw [map_sub, sub_eq_zero, map_sum]
  exact (hasSum_sum_of_ne_finset_zero fun m hm ↦ PowerSeries.X_pow_dvd_iff.mp
    (hB m (Nat.le_of_not_lt (Finset.mem_range.not.mp hm))) e he).unique
    ((PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff A).mp hf e)

lemma coeff_eq_of_X_pow_dvd_sub_ds {A : Type*} [CommRing A] {f g : A⟦X⟧} {n : ℕ}
    (h : (X : A⟦X⟧) ^ (n + 1) ∣ f - g) :
    PowerSeries.coeff n f = PowerSeries.coeff n g := by
  have h0 := PowerSeries.X_pow_dvd_iff.mp h n (Nat.lt_succ_self n); rwa [map_sub, sub_eq_zero] at h0

/-- Canonical ring homomorphism `R⟦X⟧ →+* (DualNumber R)⟦X⟧`. -/
noncomputable def inlSeries : R⟦X⟧ →+* (DualNumber R)⟦X⟧ :=
  PowerSeries.map (TrivSqZeroExt.inlHom R R)

/-- Extraction of the `\varepsilon`-component `(DualNumber R)⟦X⟧ → R⟦X⟧`. -/
noncomputable def sndSeries (F : (DualNumber R)⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (F.coeff n).snd

lemma coeff_inlSeries (f : R⟦X⟧) (n : ℕ) :
    (inlSeries f).coeff n = TrivSqZeroExt.inl (f.coeff n) :=
  PowerSeries.coeff_map (TrivSqZeroExt.inlHom R R) n f

lemma coeff_sndSeries (F : (DualNumber R)⟦X⟧) (n : ℕ) :
    (sndSeries F).coeff n = (F.coeff n).snd :=
  PowerSeries.coeff_mk n _

@[simp]
lemma sndSeries_inlSeries (f : R⟦X⟧) : sndSeries (inlSeries f) = 0 := by
  ext n; simp [coeff_sndSeries, coeff_inlSeries]

lemma sndSeries_add (F G : (DualNumber R)⟦X⟧) :
    sndSeries (F + G) = sndSeries F + sndSeries G := by
  ext n; simp [coeff_sndSeries]

lemma sndSeries_sub (F G : (DualNumber R)⟦X⟧) :
    sndSeries (F - G) = sndSeries F - sndSeries G := by
  ext n; simp [coeff_sndSeries]

lemma sndSeries_inlSeries_mul (f : R⟦X⟧) (G : (DualNumber R)⟦X⟧) :
    sndSeries (inlSeries f * G) = f * sndSeries G := by
  ext n
  rw [coeff_sndSeries, PowerSeries.coeff_mul, PowerSeries.coeff_mul, TrivSqZeroExt.snd_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [coeff_inlSeries, coeff_sndSeries]
  simp

lemma sndSeries_mul_inlSeries (F : (DualNumber R)⟦X⟧) (g : R⟦X⟧) :
    sndSeries (F * inlSeries g) = sndSeries F * g := by
  rw [mul_comm, sndSeries_inlSeries_mul, mul_comm]

lemma sndSeries_C_eps_mul_inlSeries (f : R⟦X⟧) :
    sndSeries (C (DualNumber.eps : DualNumber R) * inlSeries f) = f := by
  ext n
  rw [coeff_sndSeries, PowerSeries.coeff_C_mul, coeff_inlSeries, DualNumber.eps,
    TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inr, TrivSqZeroExt.fst_inl,
    TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_inl]
  simp

@[simp]
lemma inlSeries_X : inlSeries (X : R⟦X⟧) = (X : (DualNumber R)⟦X⟧) := by
  ext n
  · rw [coeff_inlSeries, PowerSeries.coeff_X, PowerSeries.coeff_X]
    split_ifs <;> simp
  · rw [coeff_inlSeries, PowerSeries.coeff_X, PowerSeries.coeff_X]
    split_ifs <;> simp

lemma inlSeries_invOfUnit {f : R⟦X⟧} (hf : PowerSeries.constantCoeff f = 1) :
    inlSeries (invOfUnit f 1) = invOfUnit (inlSeries f) 1 := by
  have hf' : PowerSeries.constantCoeff (inlSeries f) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_inlSeries,
      PowerSeries.coeff_zero_eq_constantCoeff, hf, TrivSqZeroExt.inl_one]
  have hu : IsUnit (inlSeries f) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hf']; exact isUnit_one
  refine hu.mul_left_cancel ?_
  rw [← map_mul, PowerSeries.mul_invOfUnit f 1 hf, map_one, PowerSeries.mul_invOfUnit _ 1 hf']

lemma one_add_C_eps_pow (k : ℕ) :
    (1 + C (DualNumber.eps : DualNumber R)) ^ k =
      1 + ((k : ℕ) : R⟦X⟧).map (TrivSqZeroExt.inlHom R R) * C DualNumber.eps := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    have heps : C (DualNumber.eps : DualNumber R) * C (DualNumber.eps : DualNumber R) = 0 := by
      rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
    have hcast : (((k + 1 : ℕ) : R⟦X⟧).map (TrivSqZeroExt.inlHom R R)) =
        ((k : ℕ) : R⟦X⟧).map (TrivSqZeroExt.inlHom R R) + 1 := by
      simp
    rw [hcast]
    calc (1 + ((k : ℕ) : R⟦X⟧).map (TrivSqZeroExt.inlHom R R) * C DualNumber.eps) *
          (1 + C DualNumber.eps)
        = 1 + (((k : ℕ) : R⟦X⟧).map (TrivSqZeroExt.inlHom R R) + 1) * C DualNumber.eps +
            ((k : ℕ) : R⟦X⟧).map (TrivSqZeroExt.inlHom R R) *
              (C DualNumber.eps * C DualNumber.eps) := by ring
      _ = _ := by rw [heps, mul_zero, add_zero]

lemma sndSeries_one_add_C_eps_pow_mul (k : ℕ) (f : R⟦X⟧) :
    sndSeries ((1 + C (DualNumber.eps : DualNumber R)) ^ k * inlSeries f) =
      ((k : ℕ) : R) • f := by
  rw [one_add_C_eps_pow, add_mul, one_mul, sndSeries_add, sndSeries_inlSeries, zero_add]
  have hmap : (((k : ℕ) : R⟦X⟧).map (TrivSqZeroExt.inlHom R R)) =
      inlSeries (((k : ℕ) : R⟦X⟧)) := rfl
  rw [hmap, mul_comm (inlSeries _) (C DualNumber.eps), mul_assoc, ← map_mul,
    sndSeries_C_eps_mul_inlSeries, PowerSeries.smul_eq_C_mul, map_natCast]

lemma one_add_C_eps_qPochhammer {u q : R⟦X⟧}
    (hu : PowerSeries.constantCoeff u = 0) (n : ℕ) :
    QAnalogue.qPochhammer ((1 + C (DualNumber.eps : DualNumber R)) * inlSeries u)
        (inlSeries q) n =
      inlSeries (QAnalogue.qPochhammer u q n) -
        C DualNumber.eps * inlSeries (QAnalogue.qPochhammer u q n *
          ∑ i ∈ Finset.range n, u * q ^ i * invOfUnit (1 - u * q ^ i) 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [QAnalogue.qPochhammer_succ_right, QAnalogue.qPochhammer_succ_right, ih]
    have heps : C (DualNumber.eps : DualNumber R) * C (DualNumber.eps : DualNumber R) = 0 := by
      rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
    have hfac : 1 - (1 + C (DualNumber.eps : DualNumber R)) * inlSeries u * inlSeries q ^ n =
        inlSeries (1 - u * q ^ n) - C DualNumber.eps * inlSeries (u * q ^ n) := by
      simp only [map_sub, map_one, map_mul, map_pow]
      ring
    have hcc : PowerSeries.constantCoeff (1 - u * q ^ n) = 1 := by simp [hu]
    rw [hfac, Finset.sum_range_succ, mul_add]
    set P := QAnalogue.qPochhammer u q n
    set S := ∑ i ∈ Finset.range n, u * q ^ i * invOfUnit (1 - u * q ^ i) 1
    have hid : P * (1 - u * q ^ n) * (S + u * q ^ n * invOfUnit (1 - u * q ^ n) 1) =
        P * (u * q ^ n) + P * S * (1 - u * q ^ n) := by
      calc P * (1 - u * q ^ n) * (S + u * q ^ n * invOfUnit (1 - u * q ^ n) 1)
          = P * ((1 - u * q ^ n) * invOfUnit (1 - u * q ^ n) 1) * (u * q ^ n) +
              P * S * (1 - u * q ^ n) := by ring
        _ = _ := by rw [PowerSeries.mul_invOfUnit _ 1 hcc, mul_one]
    calc (inlSeries P - C DualNumber.eps * inlSeries (P * S)) *
          (inlSeries (1 - u * q ^ n) - C DualNumber.eps * inlSeries (u * q ^ n))
        = (inlSeries P * inlSeries (1 - u * q ^ n)) -
            C DualNumber.eps *
              (inlSeries P * inlSeries (u * q ^ n) +
                inlSeries (P * S) * inlSeries (1 - u * q ^ n)) +
            (C DualNumber.eps * C DualNumber.eps) *
              (inlSeries (P * S) * inlSeries (u * q ^ n)) := by ring
      _ = inlSeries (P * (1 - u * q ^ n)) -
            C DualNumber.eps *
              inlSeries (P * (u * q ^ n) + P * S * (1 - u * q ^ n)) := by
          rw [heps, zero_mul, add_zero, ← map_mul, ← map_mul, ← map_mul, ← map_add]
      _ = _ := by rw [← hid, mul_add]

end DualSeries

section DualSeriesTopology

variable {R : Type*} [TopologicalSpace R]

lemma hasSum_sndSeries [CommRing R] {f : ℕ → (DualNumber R)⟦X⟧}
    {g : (DualNumber R)⟦X⟧}
    (hf : let _ : TopologicalSpace (DualNumber R) := inferInstanceAs (TopologicalSpace (R × R))
      HasSum f g) :
    HasSum (fun k ↦ sndSeries (f k)) (sndSeries g) := by
  let _ : TopologicalSpace (DualNumber R) := inferInstanceAs (TopologicalSpace (R × R))
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff] at hf ⊢
  intro d
  simp only [coeff_sndSeries, HasSum]
  exact ((continuous_snd.tendsto (g.coeff d)).comp (hf d)).congr
    fun s ↦ TrivSqZeroExt.snd_sum s _

private lemma X_pow_dvd_tprod_sub_prod_range_ds {A : Type*} [CommRing A] [TopologicalSpace A]
    [T2Space A] {g : ℕ → A⟦X⟧}
    (hg : ∀ d, ∃ B, ∀ i, B ≤ i → (X : A⟦X⟧) ^ (d + 1) ∣ g i - 1) (d N : ℕ)
    (hN : ∀ i, N ≤ i → (X : A⟦X⟧) ^ (d + 1) ∣ g i - 1) :
    (X : A⟦X⟧) ^ (d + 1) ∣ (∏' i : ℕ, g i) - ∏ i ∈ Finset.range N, g i := by
  choose B hB using hg
  have hp := PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one
    (fun n ↦ Finset.range (B n)) fun n i hi ↦
      hB n i (Nat.le_of_not_lt (Finset.mem_range.not.mp hi))
  rw [PowerSeries.X_pow_dvd_iff]; intro k hk; rw [map_sub, hp.tprod_eq, PowerSeries.coeff_mk,
    sub_eq_zero]
  refine (PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
    (Finset.range_mono (le_max_left (B k) N))
    fun i hi ↦ hB k i (Nat.le_of_not_lt
      (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hi).2))).symm.trans
    (PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
      (Finset.range_mono (le_max_right (B k) N))
      fun i hi ↦ (pow_dvd_pow (X : A⟦X⟧) (Nat.succ_le_succ (Nat.le_of_lt_succ hk))).trans
        (hN i (Nat.le_of_not_lt (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hi).2))))

lemma sndSeries_tprod_one_add_C_eps_mul [CommRing R] [T2Space R]
    {g : ℕ → R⟦X⟧} (hg0 : ∀ i, PowerSeries.constantCoeff (g i) = 0)
    (hg : ∀ d, ∃ B, ∀ i, B ≤ i → (X : R⟦X⟧) ^ (d + 1) ∣ g i) :
    let _ : TopologicalSpace (DualNumber R) := inferInstanceAs (TopologicalSpace (R × R))
    sndSeries (∏' i : ℕ, (1 + (1 + C (DualNumber.eps : DualNumber R)) * inlSeries (g i))) =
      (∏' i : ℕ, (1 + g i)) * ∑' i : ℕ, g i * invOfUnit (1 + g i) 1 := by
  let _ : TopologicalSpace (DualNumber R) := inferInstanceAs (TopologicalSpace (R × R))
  let _ : T2Space (DualNumber R) := inferInstanceAs (T2Space (R × R))
  have hfin : ∀ N : ℕ,
      (∏ i ∈ Finset.range N, (1 + (1 + C (DualNumber.eps : DualNumber R)) * inlSeries (g i))) =
        inlSeries (∏ i ∈ Finset.range N, (1 + g i)) +
          C DualNumber.eps * inlSeries ((∏ i ∈ Finset.range N, (1 + g i)) *
            ∑ i ∈ Finset.range N, g i * invOfUnit (1 + g i) 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.prod_range_succ, ih, Finset.prod_range_succ, Finset.sum_range_succ]
      have heps : C (DualNumber.eps : DualNumber R) * C (DualNumber.eps : DualNumber R) = 0 := by
        rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
      have hfac : 1 + (1 + C (DualNumber.eps : DualNumber R)) * inlSeries (g N) =
          inlSeries (1 + g N) + C DualNumber.eps * inlSeries (g N) := by
        simp only [map_add, map_one]; ring
      have hcc : PowerSeries.constantCoeff (1 + g N) = 1 := by simp [hg0 N]
      rw [hfac]
      set P := ∏ i ∈ Finset.range N, (1 + g i)
      set S := ∑ i ∈ Finset.range N, g i * invOfUnit (1 + g i) 1
      have hid : P * (1 + g N) * (S + g N * invOfUnit (1 + g N) 1) =
          P * g N + P * S * (1 + g N) := by
        calc P * (1 + g N) * (S + g N * invOfUnit (1 + g N) 1)
            = P * ((1 + g N) * invOfUnit (1 + g N) 1) * g N + P * S * (1 + g N) := by ring
          _ = _ := by rw [PowerSeries.mul_invOfUnit _ 1 hcc, mul_one]
      calc (inlSeries P + C DualNumber.eps * inlSeries (P * S)) *
            (inlSeries (1 + g N) + C DualNumber.eps * inlSeries (g N))
          = (inlSeries P * inlSeries (1 + g N)) +
              C DualNumber.eps *
                (inlSeries P * inlSeries (g N) + inlSeries (P * S) * inlSeries (1 + g N)) +
              (C DualNumber.eps * C DualNumber.eps) *
                (inlSeries (P * S) * inlSeries (g N)) := by ring
        _ = inlSeries (P * (1 + g N)) +
              C DualNumber.eps * inlSeries (P * g N + P * S * (1 + g N)) := by
            rw [heps, zero_mul, add_zero, ← map_mul, ← map_mul, ← map_mul, ← map_add]
        _ = _ := by rw [← hid, mul_add]
  have hsum_g : HasSum (fun i : ℕ ↦ g i * invOfUnit (1 + g i) 1)
      (∑' i : ℕ, g i * invOfUnit (1 + g i) 1) :=
    (summable_of_X_pow_dvd_ds fun d ↦ by
      obtain ⟨B, hB⟩ := hg d; exact ⟨B, fun i hi ↦ dvd_mul_of_dvd_left (hB i hi) _⟩).hasSum
  ext d
  obtain ⟨B, hB⟩ := hg d
  have hB_dual : ∀ i, B ≤ i →
      (X : (DualNumber R)⟦X⟧) ^ (d + 1) ∣
        (1 + (1 + C (DualNumber.eps : DualNumber R)) * inlSeries (g i)) - 1 := by
    intro i hi
    rw [add_sub_cancel_left]
    have hdvd : (X : (DualNumber R)⟦X⟧) ^ (d + 1) ∣ inlSeries (g i) := by
      obtain ⟨q, hq⟩ := hB i hi
      refine ⟨inlSeries q, ?_⟩
      rw [← inlSeries_X, ← map_pow, ← map_mul, hq]
    exact dvd_mul_of_dvd_right hdvd _
  have hp1 := X_pow_dvd_tprod_sub_prod_range_ds
    (g := fun i : ℕ ↦ 1 + (1 + C (DualNumber.eps : DualNumber R)) * inlSeries (g i))
    (fun e ↦ by
      obtain ⟨Be, hBe⟩ := hg e
      refine ⟨Be, fun i hi ↦ ?_⟩
      rw [add_sub_cancel_left]
      obtain ⟨q, hq⟩ := hBe i hi
      refine dvd_mul_of_dvd_right ⟨inlSeries q, ?_⟩ _
      rw [← inlSeries_X, ← map_pow, ← map_mul, hq]) d B hB_dual
  have hp2 := X_pow_dvd_tprod_sub_prod_range_ds (g := fun i : ℕ ↦ 1 + g i)
    (fun e ↦ by obtain ⟨Be, hBe⟩ := hg e; exact ⟨Be, fun i hi ↦ by simpa using hBe i hi⟩)
    d B (fun i hi ↦ by simpa using hB i hi)
  have hs3 := X_pow_dvd_sum_sub_ds hsum_g (d := d) (B := B)
    (fun i hi ↦ dvd_mul_of_dvd_left (hB i hi) _)
  have hc1 := coeff_eq_of_X_pow_dvd_sub_ds hp1
  rw [coeff_sndSeries]
  refine (congrArg TrivSqZeroExt.snd hc1).trans ?_
  rw [← coeff_sndSeries, hfin B, sndSeries_add, sndSeries_inlSeries,
    zero_add, sndSeries_C_eps_mul_inlSeries]
  refine coeff_eq_of_X_pow_dvd_sub_ds ?_
  set Pfin := ∏ i ∈ Finset.range B, (1 + g i)
  set Pinf := ∏' i : ℕ, (1 + g i)
  set Sfin := ∑ i ∈ Finset.range B, g i * invOfUnit (1 + g i) 1
  set Sinf := ∑' i : ℕ, g i * invOfUnit (1 + g i) 1
  have hdecomp : Pfin * Sfin - Pinf * Sinf = (Pfin - Pinf) * Sfin + Pinf * (Sfin - Sinf) := by
    ring
  rw [hdecomp]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_neg.mp (by simpa using hp2)) _)
    (dvd_mul_of_dvd_right hs3 _)

end DualSeriesTopology

end Papers.arxiv_2409_06121
