module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Günter Rote, Moritz Rüber, Morteza
   Saghafian, "Grid Peeling of Parabolas", arXiv:2402.15787 (v1),
   https://arxiv.org/abs/2402.15787v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Papers.arxiv_2402_15787.GridParabola

import PaperLib.NumberTheory.Farey.TotientAsymptotics
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# Horizontal Period Identities, Triangle Vector Asymptotics, and Reference Deviation

Exact arithmetic identities for the horizontal period `H_t`, Möbius-inversion asymptotics for the
coprime triangle vector sums `R^α(u)` and `U_t^α`, asymptotic evaluation of `H_t`, and the
fundamental-interval vertical distance bound between `P_t` and `Π_t`.

## Main declarations

* `Papers.arxiv_2402_15787.slopeVector_injOn`, `Papers.arxiv_2402_15787.vectorSliceFinset`,
  `Papers.arxiv_2402_15787.horizPeriod_eq_primSum`,
  `Papers.arxiv_2402_15787.horizPeriod_eq_sum_divisors_mul_totient`,
  `Papers.arxiv_2402_15787.horizPeriod_eq_sum_div_gcd`: edge-vector slices and `H_t` formulas.
* `Papers.arxiv_2402_15787.triangleVecSum_eq_sum_primTriangleVecSum`,
  `Papers.arxiv_2402_15787.unprimTriangleVecSum`,
  `Papers.arxiv_2402_15787.abs_primTriangleVecSum_fst_sub_le`,
  `Papers.arxiv_2402_15787.abs_primTriangleVecSum_snd_sub_le`: Möbius inversion and `R^α` bounds.
* `Papers.arxiv_2402_15787.hasSum_zeta_three_re`,
  `Papers.arxiv_2402_15787.abs_triangleVecSum_fst_sub_le`,
  `Papers.arxiv_2402_15787.abs_triangleVecSum_snd_sub_le`,
  `Papers.arxiv_2402_15787.horizPeriod_isEquivalent`,
  `Papers.arxiv_2402_15787.abs_gridParabola_sub_refParabola_le_on_Icc`: `ζ(3)` tail estimates,
  uniform `O(t² log t)` asymptotics for `U_t^α` and `H_t`, and fundamental-interval bound.

## Source correspondence

* `arXiv:2402.15787v1`, Section 4,
  Appendix A, and Appendix B.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_15787

open Set

/-! ### 1. Edge-Vector Slices and Alternative Formulas for `horizPeriod` -/

/-- On `slopeSet t`, the edge-vector map `slopeVector t` is injective. -/
theorem slopeVector_injOn (t : ℕ) : Set.InjOn (slopeVector t) (slopeSet t) := by
  intro s₁ hs₁ s₂ _ h
  have hpos : (0 : ℝ) < ((slopeVector t s₁).1 : ℝ) := by exact_mod_cast slopeVector_fst_pos hs₁
  have h1 : ((slopeVector t s₁).1 : ℝ) = ((slopeVector t s₂).1 : ℝ) :=
    by exact_mod_cast congrArg Prod.fst h
  have h2 : ((slopeVector t s₁).2 : ℝ) = ((slopeVector t s₂).2 : ℝ) :=
    by exact_mod_cast congrArg Prod.snd h
  rw [slopeVector_snd_cast, slopeVector_snd_cast, ← h1] at h2
  exact Rat.cast_injective (mul_right_cancel₀ hpos.ne' h2)

/-- Finite set of edge vectors in `V_t` whose slope lies in `(i, i + 1]`. -/
def vectorSliceFinset (t : ℕ) (i : ℤ) : Finset (ℤ × ℤ) :=
  (slopeIocFinset t (i : ℚ) ((i : ℚ) + 1)).image (slopeVector t)

theorem vectorSliceFinset_def (t : ℕ) (i : ℤ) :
    vectorSliceFinset t i =
      (slopeIocFinset t (i : ℚ) ((i : ℚ) + 1)).image (slopeVector t) := by rfl

/-- Coercing `vectorSliceFinset t i` to `Set (ℤ × ℤ)` recovers `vectorSlice t i`. -/
@[simp] theorem coe_vectorSliceFinset (t : ℕ) (i : ℤ) :
    (vectorSliceFinset t i : Set (ℤ × ℤ)) = vectorSlice t i := by
  rw [vectorSliceFinset_def, vectorSlice_def, Finset.coe_image]

@[simp] theorem mem_vectorSliceFinset {t : ℕ} {i : ℤ} {v : ℤ × ℤ} :
    v ∈ vectorSliceFinset t i ↔ v ∈ vectorSlice t i := by
  rw [← Finset.mem_coe, coe_vectorSliceFinset]

private lemma sum_filter_slopeIocFinset_zero_one {M : Type*} [AddCommMonoid M] (t : ℕ) {α : ℝ}
    (hα : α ≤ 1) (g : ℕ → ℕ → M) :
    ∑ r ∈ (slopeIocFinset t 0 1).filter (fun r : ℚ ↦ (r : ℝ) ≤ α), g r.den r.num.natAbs =
      ∑ x ∈ Finset.Icc 1 t,
        ∑ y ∈ (Finset.Icc 1 ⌊α * (x : ℝ)⌋₊).filter (Nat.Coprime x), g x y := by
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun r ↦ ⟨r.den, r.num.natAbs⟩) (fun p ↦ (p.2 : ℚ) / (p.1 : ℚ))
    ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro r hr
    obtain ⟨hrIoc, hrα⟩ := Finset.mem_filter.mp hr
    obtain ⟨hrS, hr0, _⟩ := mem_slopeIocFinset.mp hrIoc
    have hnp : 0 < r.num := Rat.num_pos.mpr hr0
    have hyc : (r.num.natAbs : ℝ) = (r.num : ℝ) := by
      simpa using congrArg (Int.cast : ℤ → ℝ) (Int.natAbs_of_nonneg hnp.le)
    have hrc : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by exact_mod_cast r.num_div_den.symm
    refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt r.pos, mem_slopeSet.mp hrS⟩,
      Finset.mem_filter.mpr ⟨mem_Icc_one_natFloor_iff.mpr
        ⟨Int.natAbs_pos.mpr hnp.ne', ?_⟩, r.reduced.symm⟩⟩
    rw [hyc]; exact (div_le_iff₀ (by exact_mod_cast r.pos)).mp (hrc ▸ hrα)
  · rintro ⟨x, y⟩ hp
    obtain ⟨hxIcc, hyFilt⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hx1, hxt⟩ := Finset.mem_Icc.mp hxIcc
    obtain ⟨hyIcc, hcop⟩ := Finset.mem_filter.mp hyFilt
    obtain ⟨hy1, hyα⟩ := mem_Icc_one_natFloor_iff.mp hyIcc
    have hden : ((y : ℚ) / (x : ℚ)).den = x := by
      simpa using Rat.den_div_eq_of_coprime (a := (y : ℤ)) (b := (x : ℤ))
        (by exact_mod_cast hx1) (by simpa using hcop.symm)
    have hleα : (((y : ℚ) / (x : ℚ) : ℚ) : ℝ) ≤ α := by
      simpa [Rat.cast_div, Rat.cast_natCast] using (div_le_iff₀ (by exact_mod_cast hx1)).mpr hyα
    refine Finset.mem_filter.mpr ⟨mem_slopeIocFinset.mpr
      ⟨by rw [mem_slopeSet, hden]; exact hxt,
       div_pos (by exact_mod_cast hy1) (by exact_mod_cast hx1),
       by exact_mod_cast hleα.trans hα⟩, hleα⟩
  · intro r hr
    have hr0 : 0 < r := (mem_slopeIocFinset.mp (Finset.mem_filter.mp hr).1).2.1
    have hnum : (r.num.natAbs : ℚ) = (r.num : ℚ) := by
      simpa using congrArg (Int.cast : ℤ → ℚ) (Int.natAbs_of_nonneg (Rat.num_pos.mpr hr0).le)
    rw [hnum, r.num_div_den]
  · rintro ⟨x, y⟩ hp
    have hx0 : (0 : ℤ) < (x : ℤ) := by
      exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).1).1
    have hcop : Nat.Coprime x y := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
    have hden : ((y : ℚ) / (x : ℚ)).den = x := by
      simpa using Rat.den_div_eq_of_coprime (a := (y : ℤ)) (b := (x : ℤ)) hx0
        (by simpa using hcop.symm)
    have hnum : ((y : ℚ) / (x : ℚ)).num = (y : ℤ) := by
      simpa using Rat.num_div_eq_of_coprime (a := (y : ℤ)) (b := (x : ℤ)) hx0
        (by simpa using hcop.symm)
    ext
    · exact hden
    · simp only [hnum, Int.natAbs_natCast]; rfl

/-- Summing `slopeVector t` over slopes in `(0, 1]` bounded by `α ≤ 1` yields `triangleVecSum t α`.
-/
theorem sum_filter_slopeIocFinset_slopeVector (t : ℕ) {α : ℝ} (hα : α ≤ 1) :
    (∑ r ∈ (slopeIocFinset t 0 1).filter (fun r : ℚ ↦ (r : ℝ) ≤ α), ((slopeVector t r).1 : ℝ),
     ∑ r ∈ (slopeIocFinset t 0 1).filter (fun r : ℚ ↦ (r : ℝ) ≤ α), ((slopeVector t r).2 : ℝ)) =
      triangleVecSum t α := by
  rw [triangleVecSum_def]
  ext
  · dsimp
    rw [← sum_filter_slopeIocFinset_zero_one t hα (fun x _ ↦ ((t / x : ℕ) : ℝ) * (x : ℝ))]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [slopeVector_fst, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
  · dsimp
    rw [← sum_filter_slopeIocFinset_zero_one t hα (fun x y ↦ ((t / x : ℕ) : ℝ) * (y : ℝ))]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr0 : 0 < r := (mem_slopeIocFinset.mp (Finset.mem_filter.mp hr).1).2.1
    have hnum : (r.num.natAbs : ℝ) = (r.num : ℝ) := by
      simpa using congrArg (Int.cast : ℤ → ℝ) (Int.natAbs_of_nonneg (Rat.num_pos.mpr hr0).le)
    rw [slopeVector_snd, Int.cast_mul, Int.cast_natCast, hnum]

/-- Primitive-vector double-sum formula for `horizPeriod t`. -/
theorem horizPeriod_eq_primSum (t : ℕ) :
    horizPeriod t =
      ∑ x ∈ Finset.Icc 1 t,
        ∑ _ ∈ (Finset.Icc 1 x).filter (fun y ↦ Nat.Coprime x y), (t / x) * x := by
  rw [horizPeriod_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hIcc : Finset.Icc 1 x = Finset.Ico 1 (1 + x) := by ext; simp; omega
  have hcard : ((Finset.Icc 1 x).filter (fun y ↦ Nat.Coprime x y)).card = Nat.totient x := by
    rw [hIcc]; exact Nat.filter_coprime_Ico_eq_totient x 1
  simp [Finset.sum_const, hcard, mul_assoc]

/-- At `α = 1`, the horizontal coordinate of `triangleVecSum t 1` equals `(horizPeriod t : ℝ)`. -/
theorem triangleVecSum_one_fst (t : ℕ) : (triangleVecSum t 1).1 = (horizPeriod t : ℝ) := by
  rw [triangleVecSum_fst, horizPeriod_eq_primSum]; simp [Nat.cast_sum, Nat.cast_mul]

private lemma sum_slopeIocFinset_zero_one_fst (t : ℕ) :
    ∑ r ∈ slopeIocFinset t 0 1, ((slopeVector t r).1 : ℝ) = (horizPeriod t : ℝ) := by
  have hfilt : (slopeIocFinset t 0 1).filter (fun r : ℚ ↦ (r : ℝ) ≤ 1) = slopeIocFinset t 0 1 :=
    Finset.filter_true_of_mem fun r hr ↦ by exact_mod_cast (mem_slopeIocFinset.mp hr).2.2
  have hreal := congrArg Prod.fst (sum_filter_slopeIocFinset_slopeVector t le_rfl)
  dsimp at hreal
  rwa [hfilt, triangleVecSum_one_fst] at hreal

/-- The sum of horizontal coordinates of vectors in `vectorSliceFinset t 0` is `horizPeriod t`. -/
theorem sum_vectorSliceFinset_zero_fst (t : ℕ) :
    ∑ v ∈ vectorSliceFinset t 0, v.1 = (horizPeriod t : ℤ) := by
  rw [vectorSliceFinset_def, Int.cast_zero, zero_add,
    Finset.sum_image ((slopeVector_injOn t).mono fun r hr ↦ (mem_slopeIocFinset.mp hr).1)]
  exact_mod_cast sum_slopeIocFinset_zero_one_fst t

/-- Right endpoint `stripRight t 1` of the slope-`1` strip equals `t / 2 + horizPeriod t`. -/
theorem stripRight_one (t : ℕ) : stripRight t 1 = (t : ℝ) / 2 + (horizPeriod t : ℝ) := by
  rw [stripRight_def, chainRightVertex_def]
  simp only [zero_le_one, ↓reduceIte]
  rw [show ∑ r ∈ slopeIocFinset t 0 1, ((slopeVector t r).1 : ℝ) = (horizPeriod t : ℝ) from
    sum_slopeIocFinset_zero_one_fst t]

/-- Divisor-totient double-sum expression for `horizPeriod t`. -/
theorem horizPeriod_eq_sum_divisors_mul_totient (t : ℕ) :
    horizPeriod t = ∑ i ∈ Finset.Icc 1 t, ∑ d ∈ i.divisors, d * Nat.totient d := by
  rw [Nat.sum_Icc_sum_divisors t (fun d _ ↦ d * Nat.totient d), horizPeriod_def]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]; ring

private lemma sum_Icc_div_gcd_eq_sum_divisors {i : ℕ} (hi : 1 ≤ i) :
    ∑ j ∈ Finset.Icc 1 i, i / Nat.gcd i j = ∑ d ∈ i.divisors, d * Nat.totient d := by
  have hIcc : Finset.Icc 1 i = insert i (Finset.Ico 1 i) := by ext; simp; omega
  have hrange : Finset.range i = insert 0 (Finset.Ico 1 i) := by ext; simp; omega
  have hswap : ∑ j ∈ Finset.Icc 1 i, i / Nat.gcd i j = ∑ j ∈ Finset.range i, i / Nat.gcd i j := by
    rw [hIcc, hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp [Nat.gcd_self, Nat.gcd_zero_right, Nat.div_self hi]
  rw [hswap, ← Finset.sum_fiberwise_of_maps_to (g := fun j ↦ Nat.gcd i j) (t := i.divisors)
    (fun j _ ↦ Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left i j, by omega⟩)]
  have hfib : ∑ g ∈ i.divisors,
        ∑ j ∈ (Finset.range i).filter (fun j ↦ Nat.gcd i j = g), i / Nat.gcd i j =
      ∑ g ∈ i.divisors, Nat.totient (i / g) * (i / g) := by
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    rw [Finset.sum_congr rfl (fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2] :
      ∀ j ∈ (Finset.range i).filter (fun j ↦ Nat.gcd i j = g), i / Nat.gcd i j = i / g),
      Finset.sum_const, smul_eq_mul, ← Nat.totient_div_of_dvd (Nat.dvd_of_mem_divisors hg)]
  rw [hfib, ← Nat.sum_divisorsAntidiagonal (fun _ d ↦ Nat.totient d * d),
    Nat.sum_divisorsAntidiagonal' (fun _ d ↦ Nat.totient d * d)]
  exact Finset.sum_congr rfl fun d _ ↦ mul_comm _ _

/-- Greatest-common-divisor double-sum expression for `horizPeriod t`. -/
theorem horizPeriod_eq_sum_div_gcd (t : ℕ) :
    horizPeriod t = ∑ i ∈ Finset.Icc 1 t, ∑ j ∈ Finset.Icc 1 i, i / Nat.gcd i j := by
  rw [horizPeriod_eq_sum_divisors_mul_totient]
  exact Finset.sum_congr rfl fun i hi ↦
    (sum_Icc_div_gcd_eq_sum_divisors (Finset.mem_Icc.mp hi).1).symm

/-! ### 2. Reduction to `R^α(u)`, Unprimitive Sums `T^α(u)`, Möbius Inversion & `R^α` Bounds -/

private lemma sum_Icc_natDiv_mul_eq_swap (t : ℕ) (g : ℕ → ℝ) :
    ∑ x ∈ Finset.Icc 1 t, ((t / x : ℕ) : ℝ) * g x =
      ∑ k ∈ Finset.Icc 1 t, ∑ x ∈ Finset.Icc 1 (t / k), g x := by
  have hlhs : ∑ x ∈ Finset.Icc 1 t, ((t / x : ℕ) : ℝ) * g x =
      ∑ x ∈ Finset.Icc 1 t, ∑ _ ∈ Finset.Icc 1 (t / x), g x :=
    Finset.sum_congr rfl fun x _ ↦ by simp [Finset.sum_const, Nat.card_Icc]
  rw [hlhs, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1⟩) (fun p ↦ ⟨p.2, p.1⟩) ?_ ?_
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) <;>
  · rintro ⟨a, b⟩ hp
    obtain ⟨ha, hb⟩ := Finset.mem_sigma.mp hp
    obtain ⟨ha1, _⟩ := Finset.mem_Icc.mp ha
    obtain ⟨hb1, hbta⟩ := Finset.mem_Icc.mp hb
    have hmul : b * a ≤ t := (Nat.le_div_iff_mul_le ha1).mp hbta
    exact Finset.mem_sigma.mpr
      ⟨Finset.mem_Icc.mpr ⟨hb1, (Nat.le_mul_of_pos_right b ha1).trans hmul⟩,
       Finset.mem_Icc.mpr ⟨ha1, (Nat.le_div_iff_mul_le hb1).mpr (mul_comm a b ▸ hmul)⟩⟩

private lemma hasSum_Icc_of_gt_zero (N : ℕ) {f : ℕ → ℝ} (hf : ∀ m, N < m → f m = 0) :
    HasSum (fun k : ℕ ↦ f (k + 1)) (∑ m ∈ Finset.Icc 1 N, f m) := by
  have hIcc : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by ext; simp
  have hsum : ∑ m ∈ Finset.Icc 1 N, f m = ∑ k ∈ Finset.range N, f (k + 1) := by
    rw [hIcc, Finset.sum_Ico_eq_sum_range, show N + 1 - 1 = N by omega]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [add_comm 1 k]
  rw [hsum]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ hf (k + 1) ?_
  simp only [Finset.mem_range, not_lt] at hk; omega

/-- Exact finite-sum decomposition of `triangleVecSum t α` in terms of `primTriangleVecSum`. -/
theorem triangleVecSum_eq_sum_primTriangleVecSum (t : ℕ) (α : ℝ) :
    triangleVecSum t α =
      (∑ k ∈ Finset.Icc 1 t, (primTriangleVecSum α ((t : ℝ) / (k : ℝ))).1,
       ∑ k ∈ Finset.Icc 1 t, (primTriangleVecSum α ((t : ℝ) / (k : ℝ))).2) := by
  have hprim (w : ℕ → ℕ → ℝ) :
      ∑ x ∈ Finset.Icc 1 t,
        ∑ y ∈ (Finset.Icc 1 ⌊α * (x : ℝ)⌋₊).filter (Nat.Coprime x), ((t / x : ℕ) : ℝ) * w x y =
      ∑ k ∈ Finset.Icc 1 t, ∑ x ∈ Finset.Icc 1 ⌊(t : ℝ) / (k : ℝ)⌋₊,
        ∑ y ∈ (Finset.Icc 1 ⌊α * (x : ℝ)⌋₊).filter (Nat.Coprime x), w x y := by
    simp_rw [← Finset.mul_sum, sum_Icc_natDiv_mul_eq_swap]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.floor_div_eq_div (K := ℝ) t k]
  rw [triangleVecSum_def]
  ext <;> dsimp <;> rw [hprim] <;> refine Finset.sum_congr rfl fun k hk ↦ ?_
  · obtain ⟨hk1, hkt⟩ := Finset.mem_Icc.mp hk
    have hle : 1 ≤ (t : ℝ) / (k : ℝ) :=
      (one_le_div (by exact_mod_cast hk1)).mpr (by exact_mod_cast hkt)
    rw [primTriangleVecSum_of_one_le α hle]
  · obtain ⟨hk1, hkt⟩ := Finset.mem_Icc.mp hk
    have hle : 1 ≤ (t : ℝ) / (k : ℝ) :=
      (one_le_div (by exact_mod_cast hk1)).mpr (by exact_mod_cast hkt)
    rw [primTriangleVecSum_of_one_le α hle]

/-- Infinite-series decomposition `(triangleVecSum t α).1 = ∑_{k ≥ 1} (R^α(t / k)).1`. -/
theorem hasSum_primTriangleVecSum_fst (t : ℕ) (α : ℝ) :
    HasSum (fun k : ℕ ↦ (primTriangleVecSum α ((t : ℝ) / ((k + 1 : ℕ) : ℝ))).1)
      (triangleVecSum t α).1 := by
  rw [congrArg Prod.fst (triangleVecSum_eq_sum_primTriangleVecSum t α)]
  refine hasSum_Icc_of_gt_zero t fun m hm ↦ ?_
  have hlt : (t : ℝ) / (m : ℝ) < 1 :=
    (div_lt_one (by exact_mod_cast (Nat.zero_le t).trans_lt hm)).mpr (by exact_mod_cast hm)
  rw [primTriangleVecSum_of_lt_one α hlt]

/-- Infinite-series decomposition `(triangleVecSum t α).2 = ∑_{k ≥ 1} (R^α(t / k)).2`. -/
theorem hasSum_primTriangleVecSum_snd (t : ℕ) (α : ℝ) :
    HasSum (fun k : ℕ ↦ (primTriangleVecSum α ((t : ℝ) / ((k + 1 : ℕ) : ℝ))).2)
      (triangleVecSum t α).2 := by
  rw [congrArg Prod.snd (triangleVecSum_eq_sum_primTriangleVecSum t α)]
  refine hasSum_Icc_of_gt_zero t fun m hm ↦ ?_
  have hlt : (t : ℝ) / (m : ℝ) < 1 :=
    (div_lt_one (by exact_mod_cast (Nat.zero_le t).trans_lt hm)).mpr (by exact_mod_cast hm)
  rw [primTriangleVecSum_of_lt_one α hlt]

/-- Unprimitive integer triangle vector sum `T^α(u) = ∑_{1 ≤ x ≤ u, 1 ≤ y ≤ α x} (x, y)`. -/
noncomputable def unprimTriangleVecSum (α u : ℝ) : ℝ × ℝ :=
  if u < 1 then (0, 0)
  else
    (∑ x ∈ Finset.Icc 1 ⌊u⌋₊, ∑ _ ∈ Finset.Icc 1 ⌊α * (x : ℝ)⌋₊, (x : ℝ),
     ∑ x ∈ Finset.Icc 1 ⌊u⌋₊, ∑ y ∈ Finset.Icc 1 ⌊α * (x : ℝ)⌋₊, (y : ℝ))

theorem unprimTriangleVecSum_def (α u : ℝ) :
    unprimTriangleVecSum α u =
      if u < 1 then (0, 0)
      else
        (∑ x ∈ Finset.Icc 1 ⌊u⌋₊, ∑ _ ∈ Finset.Icc 1 ⌊α * (x : ℝ)⌋₊, (x : ℝ),
         ∑ x ∈ Finset.Icc 1 ⌊u⌋₊, ∑ y ∈ Finset.Icc 1 ⌊α * (x : ℝ)⌋₊, (y : ℝ)) := by rfl

@[simp] theorem unprimTriangleVecSum_fst (α u : ℝ) :
    (unprimTriangleVecSum α u).1 =
      if u < 1 then 0
      else ∑ x ∈ Finset.Icc 1 ⌊u⌋₊, ∑ _ ∈ Finset.Icc 1 ⌊α * (x : ℝ)⌋₊, (x : ℝ) := by
  rw [unprimTriangleVecSum_def]; split_ifs <;> rfl

@[simp] theorem unprimTriangleVecSum_snd (α u : ℝ) :
    (unprimTriangleVecSum α u).2 =
      if u < 1 then 0
      else ∑ x ∈ Finset.Icc 1 ⌊u⌋₊, ∑ y ∈ Finset.Icc 1 ⌊α * (x : ℝ)⌋₊, (y : ℝ) := by
  rw [unprimTriangleVecSum_def]; split_ifs <;> rfl

theorem unprimTriangleVecSum_of_lt_one (α : ℝ) {u : ℝ} (hu : u < 1) :
    unprimTriangleVecSum α u = (0, 0) := by simp [unprimTriangleVecSum_def, hu]

theorem unprimTriangleVecSum_of_one_le (α : ℝ) {u : ℝ} (hu : 1 ≤ u) :
    unprimTriangleVecSum α u =
      (∑ x ∈ Finset.Icc 1 ⌊u⌋₊, ∑ _ ∈ Finset.Icc 1 ⌊α * (x : ℝ)⌋₊, (x : ℝ),
       ∑ x ∈ Finset.Icc 1 ⌊u⌋₊, ∑ y ∈ Finset.Icc 1 ⌊α * (x : ℝ)⌋₊, (y : ℝ)) := by
  simp [unprimTriangleVecSum_def, not_lt.mpr hu]

/-- Small-argument error bound on `(unprimTriangleVecSum α u).1` for `0 ≤ α ≤ 1` and `0 ≤ u < 1`. -/
theorem abs_unprimTriangleVecSum_fst_sub_le_of_lt_one {α u : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u < 1) :
    |(unprimTriangleVecSum α u).1 - α * u ^ 3 / 3| ≤ u ^ 3 / 3 := by
  simp only [unprimTriangleVecSum_fst, hu1, ↓reduceIte, zero_sub, abs_neg]
  rw [abs_of_nonneg (by positivity)]
  nlinarith [pow_nonneg hu0 3]

/-- Small-argument error bound on `(unprimTriangleVecSum α u).2` for `0 ≤ α ≤ 1` and `0 ≤ u < 1`. -/
theorem abs_unprimTriangleVecSum_snd_sub_le_of_lt_one {α u : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u < 1) :
    |(unprimTriangleVecSum α u).2 - α ^ 2 / 2 * (u ^ 3 / 3)| ≤ u ^ 3 / 3 := by
  simp only [unprimTriangleVecSum_snd, hu1, ↓reduceIte, zero_sub, abs_neg]
  rw [abs_of_nonneg (by positivity)]
  have hα2 : α ^ 2 ≤ 1 := by nlinarith
  nlinarith [pow_nonneg hu0 3]

private lemma sum_Icc_cast_id (m : ℕ) :
    ∑ y ∈ Finset.Icc 1 m, (y : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), ih]; push_cast; ring

private lemma sum_Icc_cast_sq (N : ℕ) :
    ∑ x ∈ Finset.Icc 1 N, (x : ℝ) ^ 2 = (N : ℝ) ^ 3 / 3 + (N : ℝ) ^ 2 / 2 + (N : ℝ) / 6 := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 N), ih]; push_cast; ring

private lemma abs_unprim_row_sum_sub_le {u c : ℝ} (hu : 1 ≤ u) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (row : ℕ → ℝ) (hrow : ∀ x : ℕ, |row x - c * (x : ℝ) ^ 2| ≤ (x : ℝ)) :
    |(∑ x ∈ Finset.Icc 1 ⌊u⌋₊, row x) - c * (u ^ 3 / 3)| ≤ 5 * u ^ 2 / 3 := by
  set N := ⌊u⌋₊
  have hNu : (N : ℝ) ≤ u := Nat.floor_le (by linarith)
  have hux : u - 1 ≤ (N : ℝ) := by linarith [Nat.lt_floor_add_one u]
  have hA : |(∑ x ∈ Finset.Icc 1 N, (x : ℝ) ^ 2) - u ^ 3 / 3| ≤ 2 * u ^ 2 / 3 := by
    rw [sum_Icc_cast_sq]
    have hc1' : (u - 1) ^ 3 ≤ (N : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) hux 3
    have hc2' : (N : ℝ) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (by positivity) hNu 3
    have hs1' : (u - 1) ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hux 2
    have hs2' : (N : ℝ) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by positivity) hNu 2
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hsplit : (∑ x ∈ Finset.Icc 1 N, row x) - c * (u ^ 3 / 3) =
      (∑ x ∈ Finset.Icc 1 N, (row x - c * (x : ℝ) ^ 2)) +
        c * ((∑ x ∈ Finset.Icc 1 N, (x : ℝ) ^ 2) - u ^ 3 / 3) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  have h1 : |∑ x ∈ Finset.Icc 1 N, (row x - c * (x : ℝ) ^ 2)| ≤ u ^ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ x ∈ Finset.Icc 1 N, |row x - c * (x : ℝ) ^ 2|
        ≤ ∑ x ∈ Finset.Icc 1 N, (x : ℝ) := Finset.sum_le_sum fun x _ ↦ hrow x
      _ = (N : ℝ) * ((N : ℝ) + 1) / 2 := sum_Icc_cast_id N
      _ ≤ u ^ 2 := by nlinarith
  have h2 : |c * ((∑ x ∈ Finset.Icc 1 N, (x : ℝ) ^ 2) - u ^ 3 / 3)| ≤ 2 * u ^ 2 / 3 := by
    rw [abs_mul, abs_of_nonneg hc0]
    nlinarith [abs_nonneg ((∑ x ∈ Finset.Icc 1 N, (x : ℝ) ^ 2) - u ^ 3 / 3)]
  rw [hsplit]
  linarith [abs_add_le (∑ x ∈ Finset.Icc 1 N, (row x - c * (x : ℝ) ^ 2))
    (c * ((∑ x ∈ Finset.Icc 1 N, (x : ℝ) ^ 2) - u ^ 3 / 3))]

/-- Quadratic error bound on `(unprimTriangleVecSum α u).1` for `0 ≤ α ≤ 1` and `1 ≤ u`. -/
theorem abs_unprimTriangleVecSum_fst_sub_le {α u : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hu : 1 ≤ u) :
    |(unprimTriangleVecSum α u).1 - α * u ^ 3 / 3| ≤ 5 * u ^ 2 / 3 := by
  simp only [unprimTriangleVecSum_fst, not_lt.mpr hu, ↓reduceIte]
  rw [mul_div_assoc α (u ^ 3) 3]
  refine abs_unprim_row_sum_sub_le hu hα0 hα1 _ fun x ↦ ?_
  simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hx0 : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
  have hfl1 : (⌊α * (x : ℝ)⌋₊ : ℝ) ≤ α * (x : ℝ) := Nat.floor_le (mul_nonneg hα0 hx0)
  have hfl2 : α * (x : ℝ) ≤ (⌊α * (x : ℝ)⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one (α * (x : ℝ))).le
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Quadratic error bound on `(unprimTriangleVecSum α u).2` for `0 ≤ α ≤ 1` and `1 ≤ u`. -/
theorem abs_unprimTriangleVecSum_snd_sub_le {α u : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hu : 1 ≤ u) :
    |(unprimTriangleVecSum α u).2 - α ^ 2 / 2 * (u ^ 3 / 3)| ≤ 5 * u ^ 2 / 3 := by
  simp only [unprimTriangleVecSum_snd, not_lt.mpr hu, ↓reduceIte]
  refine abs_unprim_row_sum_sub_le hu (by positivity) (by nlinarith) _ fun x ↦ ?_
  rw [sum_Icc_cast_id]
  have hx0 : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
  set m : ℝ := (⌊α * (x : ℝ)⌋₊ : ℝ)
  set r : ℝ := α * (x : ℝ) - m
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have hr0 : 0 ≤ r := sub_nonneg.mpr (Nat.floor_le (mul_nonneg hα0 hx0))
  have hr1 : r ≤ 1 := by linarith [Nat.lt_floor_add_one (α * (x : ℝ))]
  have hmr : α * (x : ℝ) = m + r := by ring
  have hsub : m * (m + 1) / 2 - α ^ 2 / 2 * (x : ℝ) ^ 2 = m * (m + 1) / 2 - (m + r) ^ 2 / 2 := by
    rw [show α ^ 2 / 2 * (x : ℝ) ^ 2 = (α * (x : ℝ)) ^ 2 / 2 by ring, hmr]
  rw [hsub]
  have hp1 : 0 ≤ m * (1 - r) := mul_nonneg hm0 (sub_nonneg.mpr hr1)
  have hp2 : 0 ≤ r * (1 - r) := mul_nonneg hr0 (sub_nonneg.mpr hr1)
  have hp3 : 0 ≤ m * r := mul_nonneg hm0 hr0
  exact (abs_le.mpr ⟨by nlinarith, by nlinarith⟩ :
    |m * (m + 1) / 2 - (m + r) ^ 2 / 2| ≤ (m + r) / 2).trans (by rw [← hmr]; nlinarith)

private lemma sum_divisors_moebius_real (g : ℕ) :
    ∑ n ∈ g.divisors, (ArithmeticFunction.moebius n : ℝ) = if g = 1 then 1 else 0 := by
  have hz : ∑ n ∈ g.divisors, ArithmeticFunction.moebius n = if g = 1 then (1 : ℤ) else 0 := by
    have h := DFunLike.congr_fun ArithmeticFunction.moebius_mul_coe_zeta g
    rwa [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  have hr := congrArg (Int.cast : ℤ → ℝ) hz
  simpa only [Int.cast_sum, apply_ite (Int.cast : ℤ → ℝ), Int.cast_one, Int.cast_zero] using hr

private lemma primSum_eq_sum_moebius_unprimSum (α : ℝ) (u : ℝ) (w : ℕ → ℕ → ℝ)
    (hw : ∀ n x y : ℕ, w (n * x) (n * y) = (n : ℝ) * w x y) :
    ∑ x ∈ Finset.Icc 1 ⌊u⌋₊,
        ∑ y ∈ (Finset.Icc 1 ⌊α * (x : ℝ)⌋₊).filter (Nat.Coprime x), w x y =
      ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, (ArithmeticFunction.moebius n : ℝ) * (n : ℝ) *
        ∑ x' ∈ Finset.Icc 1 ⌊u / (n : ℝ)⌋₊, ∑ y' ∈ Finset.Icc 1 ⌊α * (x' : ℝ)⌋₊, w x' y' := by
  set N := ⌊u⌋₊
  have hlhs : ∑ x ∈ Finset.Icc 1 N,
        ∑ y ∈ (Finset.Icc 1 ⌊α * (x : ℝ)⌋₊).filter (Nat.Coprime x), w x y =
      ∑ x ∈ Finset.Icc 1 N, ∑ y ∈ Finset.Icc 1 ⌊α * (x : ℝ)⌋₊,
        ∑ n ∈ (Nat.gcd x y).divisors, (ArithmeticFunction.moebius n : ℝ) * w x y := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.sum_mul, sum_divisors_moebius_real]
    by_cases hcop : Nat.gcd x y = 1
    · have hc : Nat.Coprime x y := hcop; simp [hc]
    · have hc : ¬ Nat.Coprime x y := hcop; simp [hc]
  have hrhs : ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℝ) * (n : ℝ) *
        ∑ x' ∈ Finset.Icc 1 ⌊u / (n : ℝ)⌋₊, ∑ y' ∈ Finset.Icc 1 ⌊α * (x' : ℝ)⌋₊, w x' y' =
      ∑ n ∈ Finset.Icc 1 N, ∑ x' ∈ Finset.Icc 1 (N / n), ∑ y' ∈ Finset.Icc 1 ⌊α * (x' : ℝ)⌋₊,
        (ArithmeticFunction.moebius n : ℝ) * w (n * x') (n * y') := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Nat.floor_div_natCast u n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y' _ ↦ by rw [hw, mul_assoc]
  rw [hlhs, hrhs, Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p ↦ ⟨⟨p.2, p.1.1 / p.2⟩, p.1.2 / p.2⟩)
    (fun q ↦ ⟨⟨q.1.1 * q.1.2, q.1.1 * q.2⟩, q.1.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨x, y⟩, n⟩ hp
    obtain ⟨hxy, hnDiv⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hxIcc, hyIcc⟩ := Finset.mem_sigma.mp hxy
    obtain ⟨hx1, hxN⟩ := Finset.mem_Icc.mp hxIcc
    obtain ⟨hy1, hyα⟩ := mem_Icc_one_natFloor_iff.mp hyIcc
    have hngcd : n ∣ Nat.gcd x y := Nat.dvd_of_mem_divisors hnDiv
    have hnpos : 1 ≤ n := Nat.pos_of_mem_divisors hnDiv
    have hnx := Nat.mul_div_cancel' (hngcd.trans (Nat.gcd_dvd_left x y))
    have hny := Nat.mul_div_cancel' (hngcd.trans (Nat.gcd_dvd_right x y))
    have hx'1 : 1 ≤ x / n :=
      Nat.div_pos (Nat.le_of_dvd hx1 (hngcd.trans (Nat.gcd_dvd_left x y))) hnpos
    have hy'1 : 1 ≤ y / n :=
      Nat.div_pos (Nat.le_of_dvd hy1 (hngcd.trans (Nat.gcd_dvd_right x y))) hnpos
    have hxR : (n : ℝ) * ((x / n : ℕ) : ℝ) = (x : ℝ) := by exact_mod_cast hnx
    have hyR : (n : ℝ) * ((y / n : ℕ) : ℝ) = (y : ℝ) := by exact_mod_cast hny
    have hy'α : ((y / n : ℕ) : ℝ) ≤ α * ((x / n : ℕ) : ℝ) := by
      refine le_of_mul_le_mul_left ?_ (by exact_mod_cast hnpos : (0 : ℝ) < (n : ℝ))
      calc (n : ℝ) * ((y / n : ℕ) : ℝ) = (y : ℝ) := hyR
        _ ≤ α * (x : ℝ) := hyα
        _ = (n : ℝ) * (α * ((x / n : ℕ) : ℝ)) := by rw [← hxR]; ring
    exact Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr
      ⟨Finset.mem_Icc.mpr
        ⟨hnpos, (Nat.le_of_dvd hx1 (hngcd.trans (Nat.gcd_dvd_left x y))).trans hxN⟩,
       Finset.mem_Icc.mpr ⟨hx'1, Nat.div_le_div_right hxN⟩⟩,
      mem_Icc_one_natFloor_iff.mpr ⟨hy'1, hy'α⟩⟩
  · rintro ⟨⟨n, x'⟩, y'⟩ hq
    obtain ⟨hnx', hy'Icc⟩ := Finset.mem_sigma.mp hq
    obtain ⟨hnIcc, hx'Icc⟩ := Finset.mem_sigma.mp hnx'
    obtain ⟨hn1, _⟩ := Finset.mem_Icc.mp hnIcc
    obtain ⟨hx'1, hx'Nn⟩ := Finset.mem_Icc.mp hx'Icc
    obtain ⟨hy'1, hy'α⟩ := mem_Icc_one_natFloor_iff.mp hy'Icc
    have hx1 : 1 ≤ n * x' := Nat.mul_pos hn1 hx'1
    have hxN : n * x' ≤ N := by linarith [(Nat.le_div_iff_mul_le hn1).mp hx'Nn]
    have hyα : ((n * y' : ℕ) : ℝ) ≤ α * ((n * x' : ℕ) : ℝ) := by
      push_cast; nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
    exact Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr
      ⟨Finset.mem_Icc.mpr ⟨hx1, hxN⟩, mem_Icc_one_natFloor_iff.mpr ⟨Nat.mul_pos hn1 hy'1, hyα⟩⟩,
      Nat.mem_divisors.mpr ⟨Nat.dvd_gcd ⟨x', rfl⟩ ⟨y', rfl⟩,
        Nat.gcd_ne_zero_left (Nat.ne_of_gt hx1)⟩⟩
  · rintro ⟨⟨x, y⟩, n⟩ hp
    have hngcd := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp).2
    ext <;> simp [Nat.mul_div_cancel' (hngcd.trans (Nat.gcd_dvd_left x y)),
      Nat.mul_div_cancel' (hngcd.trans (Nat.gcd_dvd_right x y))]
  · rintro ⟨⟨n, x'⟩, y'⟩ hq
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hq).1).1).1
    ext <;> simp [Nat.mul_div_right _ hn1]
  · rintro ⟨⟨x, y⟩, n⟩ hp
    have hngcd := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp).2
    rw [Nat.mul_div_cancel' (hngcd.trans (Nat.gcd_dvd_left x y)),
      Nat.mul_div_cancel' (hngcd.trans (Nat.gcd_dvd_right x y))]

/-- Möbius-inversion formula for `(primTriangleVecSum α u).1` when `1 ≤ u`. -/
theorem primTriangleVecSum_fst_eq_sum_moebius (α : ℝ) {u : ℝ} (hu : 1 ≤ u) :
    (primTriangleVecSum α u).1 =
      ∑ n ∈ Finset.Icc 1 ⌊u⌋₊,
        (ArithmeticFunction.moebius n : ℝ) * (n : ℝ) *
          (unprimTriangleVecSum α (u / (n : ℝ))).1 := by
  rw [primTriangleVecSum_of_one_le α hu]; dsimp
  rw [primSum_eq_sum_moebius_unprimSum α u (fun x _ ↦ (x : ℝ)) (fun n x _ ↦ by push_cast; ring)]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
  have hnu : (n : ℝ) ≤ u := (Nat.cast_le.mpr hnN).trans (Nat.floor_le (by linarith))
  rw [unprimTriangleVecSum_of_one_le α ((one_le_div (by exact_mod_cast hn1)).mpr hnu)]

/-- Möbius-inversion formula for `(primTriangleVecSum α u).2` when `1 ≤ u`. -/
theorem primTriangleVecSum_snd_eq_sum_moebius (α : ℝ) {u : ℝ} (hu : 1 ≤ u) :
    (primTriangleVecSum α u).2 =
      ∑ n ∈ Finset.Icc 1 ⌊u⌋₊,
        (ArithmeticFunction.moebius n : ℝ) * (n : ℝ) *
          (unprimTriangleVecSum α (u / (n : ℝ))).2 := by
  rw [primTriangleVecSum_of_one_le α hu]; dsimp
  rw [primSum_eq_sum_moebius_unprimSum α u (fun _ y ↦ (y : ℝ)) (fun n _ y ↦ by push_cast; ring)]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
  have hnu : (n : ℝ) ≤ u := (Nat.cast_le.mpr hnN).trans (Nat.floor_le (by linarith))
  rw [unprimTriangleVecSum_of_one_le α ((one_le_div (by exact_mod_cast hn1)).mpr hnu)]

/-- Infinite-series Möbius-inversion formula for `(primTriangleVecSum α u).1` when `1 ≤ u`. -/
theorem hasSum_moebius_mul_unprimTriangleVecSum_fst (α : ℝ) {u : ℝ} (hu : 1 ≤ u) :
    HasSum (fun k : ℕ ↦ (ArithmeticFunction.moebius (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
      (unprimTriangleVecSum α (u / ((k + 1 : ℕ) : ℝ))).1) (primTriangleVecSum α u).1 := by
  rw [primTriangleVecSum_fst_eq_sum_moebius α hu]
  refine hasSum_Icc_of_gt_zero ⌊u⌋₊ fun m hm ↦ ?_
  have hlt1 : u / (m : ℝ) < 1 := (div_lt_one (by exact_mod_cast (Nat.zero_le _).trans_lt hm)).mpr
    ((Nat.lt_floor_add_one u).trans_le (by exact_mod_cast hm))
  simp [unprimTriangleVecSum_of_lt_one α hlt1]

/-- Infinite-series Möbius-inversion formula for `(primTriangleVecSum α u).2` when `1 ≤ u`. -/
theorem hasSum_moebius_mul_unprimTriangleVecSum_snd (α : ℝ) {u : ℝ} (hu : 1 ≤ u) :
    HasSum (fun k : ℕ ↦ (ArithmeticFunction.moebius (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
      (unprimTriangleVecSum α (u / ((k + 1 : ℕ) : ℝ))).2) (primTriangleVecSum α u).2 := by
  rw [primTriangleVecSum_snd_eq_sum_moebius α hu]
  refine hasSum_Icc_of_gt_zero ⌊u⌋₊ fun m hm ↦ ?_
  have hlt1 : u / (m : ℝ) < 1 := (div_lt_one (by exact_mod_cast (Nat.zero_le _).trans_lt hm)).mpr
    ((Nat.lt_floor_add_one u).trans_le (by exact_mod_cast hm))
  simp [unprimTriangleVecSum_of_lt_one α hlt1]

private lemma abs_moebius_cubic_approx_le {u c : ℝ} (hu : 1 ≤ u) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (T : ℝ → ℝ) (hT : ∀ v : ℝ, 1 ≤ v → |T v - c * v ^ 3 / 3| ≤ 5 * v ^ 2 / 3) :
    |(∑ n ∈ Finset.Icc 1 ⌊u⌋₊, (ArithmeticFunction.moebius n : ℝ) * (n : ℝ) * T (u / (n : ℝ))) -
        2 / Real.pi ^ 2 * (u ^ 3 * c)| ≤
      u ^ 2 * (5 / 3 * Real.log u + 7 / 3) := by
  set N := ⌊u⌋₊
  have hN1 : 1 ≤ N := (Nat.one_le_floor_iff u).mpr hu
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hNu : (N : ℝ) ≤ u := Nat.floor_le (by linarith)
  have hu2N : u ≤ 2 * (N : ℝ) := by
    linarith [Nat.lt_floor_add_one u, show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN1]
  set S : ℝ := ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℝ) / (n : ℝ) ^ 2
  have hsplit : (∑ n ∈ Finset.Icc 1 N,
        (ArithmeticFunction.moebius n : ℝ) * (n : ℝ) * T (u / (n : ℝ))) -
        2 / Real.pi ^ 2 * (u ^ 3 * c) =
      (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℝ) * (n : ℝ) *
        (T (u / (n : ℝ)) - c * (u / (n : ℝ)) ^ 3 / 3)) +
        (S - 6 / Real.pi ^ 2) * (c * u ^ 3 / 3) := by
    have hSmul : S * (c * u ^ 3 / 3) = ∑ n ∈ Finset.Icc 1 N,
        (ArithmeticFunction.moebius n : ℝ) * (n : ℝ) * (c * (u / (n : ℝ)) ^ 3 / 3) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.mem_Icc.mp hn).1)
      field_simp
    have hdiff : ∑ n ∈ Finset.Icc 1 N,
          (ArithmeticFunction.moebius n : ℝ) * (n : ℝ) * T (u / (n : ℝ)) -
        ∑ n ∈ Finset.Icc 1 N,
          (ArithmeticFunction.moebius n : ℝ) * (n : ℝ) * (c * (u / (n : ℝ)) ^ 3 / 3) =
        ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℝ) * (n : ℝ) *
          (T (u / (n : ℝ)) - c * (u / (n : ℝ)) ^ 3 / 3) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun n _ ↦ by ring
    have hpi : 2 / Real.pi ^ 2 * (u ^ 3 * c) = 6 / Real.pi ^ 2 * (c * u ^ 3 / 3) := by ring
    rw [hpi]
    linarith
  have h1 : |∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℝ) * (n : ℝ) *
        (T (u / (n : ℝ)) - c * (u / (n : ℝ)) ^ 3 / 3)| ≤ 5 / 3 * u ^ 2 * (Real.log u + 1) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ n ∈ Finset.Icc 1 N, |(ArithmeticFunction.moebius n : ℝ) * (n : ℝ) *
          (T (u / (n : ℝ)) - c * (u / (n : ℝ)) ^ 3 / 3)|
        ≤ ∑ n ∈ Finset.Icc 1 N, 5 / 3 * u ^ 2 * (n : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
          have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
          have hmu : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
          have hTn := hT (u / (n : ℝ)) ((one_le_div hnR).mpr ((Nat.cast_le.mpr hnN).trans hNu))
          rw [abs_mul, abs_mul, abs_of_pos hnR]
          calc |(ArithmeticFunction.moebius n : ℝ)| * (n : ℝ) *
                |T (u / (n : ℝ)) - c * (u / (n : ℝ)) ^ 3 / 3|
              ≤ 1 * (n : ℝ) * (5 * (u / (n : ℝ)) ^ 2 / 3) := by gcongr
            _ = 5 / 3 * u ^ 2 * (n : ℝ)⁻¹ := by field_simp
      _ = 5 / 3 * u ^ 2 * ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ := by rw [← Finset.mul_sum]
      _ ≤ 5 / 3 * u ^ 2 * (Real.log u + 1) := by
          gcongr
          exact (Nat.sum_Icc_inv_le_log_add_one hN1).trans (by gcongr)
  have h2 : |(S - 6 / Real.pi ^ 2) * (c * u ^ 3 / 3)| ≤ 2 / 3 * u ^ 2 := by
    have hcu_nn : 0 ≤ c * u ^ 3 / 3 := by
      exact div_nonneg (mul_nonneg hc0 (pow_nonneg (by linarith : 0 ≤ u) 3)) (by norm_num)
    rw [abs_mul, abs_of_nonneg hcu_nn]
    have hcu : c * u ^ 3 / 3 ≤ u ^ 2 * (2 * (N : ℝ)) / 3 := by
      have hu3 : c * u ^ 3 ≤ u ^ 3 := by nlinarith [pow_nonneg (by linarith : 0 ≤ u) 3]
      nlinarith [sq_nonneg u]
    calc |S - 6 / Real.pi ^ 2| * (c * u ^ 3 / 3)
        ≤ (1 / (N : ℝ)) * (u ^ 2 * (2 * (N : ℝ)) / 3) :=
          mul_le_mul (ArithmeticFunction.abs_sum_Icc_moebius_div_sq_sub_le hN1) hcu
            hcu_nn (by positivity)
      _ = 2 / 3 * u ^ 2 := by field_simp
  rw [hsplit]
  linarith [abs_add_le
    (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℝ) * (n : ℝ) *
      (T (u / (n : ℝ)) - c * (u / (n : ℝ)) ^ 3 / 3))
    ((S - 6 / Real.pi ^ 2) * (c * u ^ 3 / 3))]

/-- Uniform explicit error bound on `(primTriangleVecSum α u).1` for `0 ≤ α ≤ 1` and `1 ≤ u`. -/
theorem abs_primTriangleVecSum_fst_sub_le {α u : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hu : 1 ≤ u) :
    |(primTriangleVecSum α u).1 - 2 / Real.pi ^ 2 * (u ^ 3 * α)| ≤
      u ^ 2 * (5 / 3 * Real.log u + 7 / 3) := by
  rw [primTriangleVecSum_fst_eq_sum_moebius α hu]
  exact abs_moebius_cubic_approx_le hu hα0 hα1 _
    fun _ hv ↦ abs_unprimTriangleVecSum_fst_sub_le hα0 hα1 hv

/-- Uniform explicit error bound on `(primTriangleVecSum α u).2` for `0 ≤ α ≤ 1` and `1 ≤ u`. -/
theorem abs_primTriangleVecSum_snd_sub_le {α u : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hu : 1 ≤ u) :
    |(primTriangleVecSum α u).2 - 2 / Real.pi ^ 2 * (u ^ 3 * α ^ 2 / 2)| ≤
      u ^ 2 * (5 / 3 * Real.log u + 7 / 3) := by
  rw [primTriangleVecSum_snd_eq_sum_moebius α hu,
    show u ^ 3 * α ^ 2 / 2 = u ^ 3 * (α ^ 2 / 2) by ring]
  refine abs_moebius_cubic_approx_le hu (by positivity) (by nlinarith)
    (fun v ↦ (unprimTriangleVecSum α v).2) fun v hv ↦ ?_
  rw [show α ^ 2 / 2 * v ^ 3 / 3 = α ^ 2 / 2 * (v ^ 3 / 3) by ring]
  exact abs_unprimTriangleVecSum_snd_sub_le hα0 hα1 hv

/-- Uniform `u² log u` bound on `(primTriangleVecSum α u).1` for `0 ≤ α ≤ 1` and `2 ≤ u`. -/
theorem abs_primTriangleVecSum_fst_sub_le_of_two_le {α u : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hu : 2 ≤ u) :
    |(primTriangleVecSum α u).1 - 2 / Real.pi ^ 2 * (u ^ 3 * α)| ≤ 6 * (u ^ 2 * Real.log u) := by
  have h := abs_primTriangleVecSum_fst_sub_le hα0 hα1 (by linarith)
  have hlog : 0.6931471803 < Real.log u :=
    Real.log_two_gt_d9.trans_le (Real.log_le_log (by norm_num) hu)
  nlinarith [sq_nonneg u]

/-- Uniform `u² log u` bound on `(primTriangleVecSum α u).2` for `0 ≤ α ≤ 1` and `2 ≤ u`. -/
theorem abs_primTriangleVecSum_snd_sub_le_of_two_le {α u : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hu : 2 ≤ u) :
    |(primTriangleVecSum α u).2 - 2 / Real.pi ^ 2 * (u ^ 3 * α ^ 2 / 2)| ≤
      6 * (u ^ 2 * Real.log u) := by
  have h := abs_primTriangleVecSum_snd_sub_le hα0 hα1 (by linarith)
  have hlog : 0.6931471803 < Real.log u :=
    Real.log_two_gt_d9.trans_le (Real.log_le_log (by norm_num) hu)
  nlinarith [sq_nonneg u]

/-- Asymptotic `O(u² log u)` bound for `(primTriangleVecSum α u).1` when `α ∈ [0, 1]`. -/
theorem primTriangleVecSum_fst_sub_isBigO {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    Asymptotics.IsBigO Filter.atTop
      (fun u : ℝ ↦ (primTriangleVecSum α u).1 - 2 / Real.pi ^ 2 * (u ^ 3 * α))
      (fun u : ℝ ↦ u ^ 2 * Real.log u) := by
  refine Asymptotics.IsBigO.of_bound 6 (Filter.eventually_atTop.mpr ⟨2, fun u hu ↦ ?_⟩)
  have hpos : 0 ≤ u ^ 2 * Real.log u := mul_nonneg (sq_nonneg u) (Real.log_nonneg (by linarith))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpos]
  exact abs_primTriangleVecSum_fst_sub_le_of_two_le hα.1 hα.2 hu

/-- Asymptotic `O(u² log u)` bound for `(primTriangleVecSum α u).2` when `α ∈ [0, 1]`. -/
theorem primTriangleVecSum_snd_sub_isBigO {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    Asymptotics.IsBigO Filter.atTop
      (fun u : ℝ ↦ (primTriangleVecSum α u).2 - 2 / Real.pi ^ 2 * (u ^ 3 * α ^ 2 / 2))
      (fun u : ℝ ↦ u ^ 2 * Real.log u) := by
  refine Asymptotics.IsBigO.of_bound 6 (Filter.eventually_atTop.mpr ⟨2, fun u hu ↦ ?_⟩)
  have hpos : 0 ≤ u ^ 2 * Real.log u := mul_nonneg (sq_nonneg u) (Real.log_nonneg (by linarith))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpos]
  exact abs_primTriangleVecSum_snd_sub_le_of_two_le hα.1 hα.2 hu

/-! ### 3. Series for `ζ(3)` and Asymptotics of `triangleVecSum` and `horizPeriod` -/

/-- Real Dirichlet series `∑_{n ≥ 0} 1 / (n + 1)³ = Re(ζ(3))` for Apéry's constant. -/
theorem hasSum_zeta_three_re :
    HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℝ) ^ 3)) (riemannZeta 3).re := by
  have hL : HasSum (LSeries.term 1 (3 : ℂ)) (riemannZeta 3) :=
    LSeriesHasSum_one (by norm_num : 1 < ((3 : ℂ)).re)
  have hshift : HasSum (fun n : ℕ ↦ LSeries.term 1 (3 : ℂ) (n + 1)) (riemannZeta 3) := by
    simpa [Finset.sum_range_one, LSeries.term_zero] using (hasSum_nat_add_iff' 1).mpr hL
  refine (Complex.reCLM.hasSum hshift).congr_fun fun n ↦ ?_
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), Pi.one_apply,
    show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
  exact (Complex.ofReal_re (1 / ((n + 1 : ℝ) ^ 3))).symm ▸ by push_cast; rfl

/-- Apéry's constant satisfies `1 < (riemannZeta 3).re`. -/
theorem one_lt_riemannZeta_three_re : 1 < (riemannZeta 3).re := by
  have hc := hasSum_zeta_three_re
  have hle : ∑ n ∈ Finset.range 2, 1 / ((n + 1 : ℝ) ^ 3) ≤ (riemannZeta 3).re := by
    rw [← hc.tsum_eq]
    exact hc.summable.sum_le_tsum (Finset.range 2) (fun _ _ ↦ by positivity)
  linarith [show ∑ n ∈ Finset.range 2, 1 / ((n + 1 : ℝ) ^ 3) = 9 / 8 by
    norm_num [Finset.sum_range_succ]]

/-- Positivity of the universal grid-peeling scaling constant `gridPeelingConst`. -/
theorem gridPeelingConst_pos : 0 < gridPeelingConst := by
  rw [gridPeelingConst_def]
  exact Real.rpow_pos_of_pos (div_pos (sq_pos_of_pos Real.pi_pos)
    (by linarith [one_lt_riemannZeta_three_re])) _

/-- Quantitative `1 / t²` tail estimate for the partial sums of `ζ(3)`. -/
theorem abs_sum_Icc_inv_cube_sub_zeta_three_le {t : ℕ} (ht : 1 ≤ t) :
    |(∑ k ∈ Finset.Icc 1 t, 1 / (k : ℝ) ^ 3) - (riemannZeta 3).re| ≤ 1 / (t : ℝ) ^ 2 := by
  have hc := hasSum_zeta_three_re
  have hsplit := hc.summable.sum_add_tsum_nat_add t
  rw [hc.tsum_eq] at hsplit
  have hIcc : Finset.Icc 1 t = Finset.Ico 1 (t + 1) := by ext; simp
  have hrange : ∑ k ∈ Finset.Icc 1 t, 1 / (k : ℝ) ^ 3 =
      ∑ n ∈ Finset.range t, 1 / ((n + 1 : ℝ) ^ 3) := by
    rw [hIcc, Finset.sum_Ico_eq_sum_range, show t + 1 - 1 = t by omega]
    exact Finset.sum_congr rfl fun n _ ↦ by push_cast; ring_nf
  have hsub : (∑ k ∈ Finset.Icc 1 t, 1 / (k : ℝ) ^ 3) - (riemannZeta 3).re =
      -∑' j : ℕ, 1 / (((j + t : ℕ) : ℝ) + 1) ^ 3 := by linarith
  rw [hsub, abs_neg, abs_of_nonneg (tsum_nonneg fun _ ↦ by positivity)]
  refine Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) fun M ↦ ?_
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hstep : ∀ j : ℕ, 1 / (((j + t : ℕ) : ℝ) + 1) ^ 3 ≤
      (1 / (t : ℝ)) * (1 / ((t + j : ℕ) : ℝ) - 1 / ((t + (j + 1) : ℕ) : ℝ)) := by
    intro j
    set m : ℝ := ((t + j : ℕ) : ℝ)
    have htm : (t : ℝ) ≤ m := by dsimp [m]; exact_mod_cast Nat.le_add_right t j
    have hmpos : 0 < m := htpos.trans_le htm
    have heq1 : (((j + t : ℕ) : ℝ) + 1) = m + 1 := by simp [m, add_comm]
    have heq2 : ((t + (j + 1) : ℕ) : ℝ) = m + 1 := by simp [m]; ring
    rw [heq1, heq2, div_sub_div _ _ hmpos.ne' (by linarith), one_mul, mul_one,
      add_sub_cancel_left, one_div_mul_one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    calc (t : ℝ) * (m * (m + 1)) ≤ m * (m * (m + 1)) := by gcongr
      _ = m ^ 2 * (m + 1) := by ring
      _ ≤ (m + 1) ^ 2 * (m + 1) := by gcongr; linarith
      _ = (m + 1) ^ 3 := by ring
  calc ∑ j ∈ Finset.range M, 1 / (((j + t : ℕ) : ℝ) + 1) ^ 3
      ≤ ∑ j ∈ Finset.range M,
          (1 / (t : ℝ)) * (1 / ((t + j : ℕ) : ℝ) - 1 / ((t + (j + 1) : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun j _ ↦ hstep j
    _ = (1 / (t : ℝ)) * (1 / ((t + 0 : ℕ) : ℝ) - 1 / ((t + M : ℕ) : ℝ)) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub' (fun j ↦ 1 / ((t + j : ℕ) : ℝ)) M]
    _ ≤ 1 / (t : ℝ) ^ 2 := by
        simp only [Nat.add_zero]
        have hpos : (0 : ℝ) ≤ 1 / ((t + M : ℕ) : ℝ) := by positivity
        nlinarith [show (0 : ℝ) ≤ 1 / (t : ℝ) by positivity,
          show (1 / (t : ℝ)) * (1 / (t : ℝ)) = 1 / (t : ℝ) ^ 2 by ring]

private lemma sum_Icc_inv_sq_le_two (t : ℕ) :
    ∑ k ∈ Finset.Icc 1 t, 1 / (k : ℝ) ^ 2 ≤ 2 := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · suffices h : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ) ^ 2 ≤ 2 - 1 / (n : ℝ) by
      linarith [h t ht, show (0 : ℝ) ≤ 1 / (t : ℝ) by positivity]
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · norm_num
      · rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m)]
        have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        have hstep : 1 / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
          rw [show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring,
            div_sub_div _ _ hmpos.ne' (by linarith), one_mul, mul_one, add_sub_cancel_left]
          exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
        linarith [ih hm]

private lemma abs_sum_prim_sub_zeta_three_le {t : ℕ} (ht : 2 ≤ t) {c : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) (R : ℝ → ℝ)
    (hR : ∀ u : ℝ, 1 ≤ u → |R u - 2 / Real.pi ^ 2 * (u ^ 3 * c)| ≤
      u ^ 2 * (5 / 3 * Real.log u + 7 / 3)) :
    |(∑ k ∈ Finset.Icc 1 t, R ((t : ℝ) / (k : ℝ))) -
        2 * (riemannZeta 3).re / Real.pi ^ 2 * ((t : ℝ) ^ 3 * c)| ≤
      11 * ((t : ℝ) ^ 2 * Real.log (t : ℝ)) := by
  have ht1 : 1 ≤ t := by omega
  have htR2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hlog : 0.6931471803 < Real.log (t : ℝ) :=
    Real.log_two_gt_d9.trans_le (Real.log_le_log (by norm_num) htR2)
  have hsplit : (∑ k ∈ Finset.Icc 1 t, R ((t : ℝ) / (k : ℝ))) -
        2 * (riemannZeta 3).re / Real.pi ^ 2 * ((t : ℝ) ^ 3 * c) =
      (∑ k ∈ Finset.Icc 1 t,
        (R ((t : ℝ) / (k : ℝ)) - 2 / Real.pi ^ 2 * (((t : ℝ) / (k : ℝ)) ^ 3 * c))) +
        2 / Real.pi ^ 2 * ((t : ℝ) ^ 3 * c) *
          ((∑ k ∈ Finset.Icc 1 t, 1 / (k : ℝ) ^ 3) - (riemannZeta 3).re) := by
    have hmul : 2 / Real.pi ^ 2 * ((t : ℝ) ^ 3 * c) * ∑ k ∈ Finset.Icc 1 t, 1 / (k : ℝ) ^ 3 =
        ∑ k ∈ Finset.Icc 1 t, 2 / Real.pi ^ 2 * (((t : ℝ) / (k : ℝ)) ^ 3 * c) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hsub : ∑ k ∈ Finset.Icc 1 t, R ((t : ℝ) / (k : ℝ)) -
        ∑ k ∈ Finset.Icc 1 t, 2 / Real.pi ^ 2 * (((t : ℝ) / (k : ℝ)) ^ 3 * c) =
        ∑ k ∈ Finset.Icc 1 t,
          (R ((t : ℝ) / (k : ℝ)) - 2 / Real.pi ^ 2 * (((t : ℝ) / (k : ℝ)) ^ 3 * c)) := by
      rw [Finset.sum_sub_distrib]
    have hzeta : 2 * (riemannZeta 3).re / Real.pi ^ 2 * ((t : ℝ) ^ 3 * c) =
        2 / Real.pi ^ 2 * ((t : ℝ) ^ 3 * c) * (riemannZeta 3).re := by ring
    rw [hzeta]; linarith
  have h1 : |∑ k ∈ Finset.Icc 1 t,
        (R ((t : ℝ) / (k : ℝ)) - 2 / Real.pi ^ 2 * (((t : ℝ) / (k : ℝ)) ^ 3 * c))| ≤
      2 * ((t : ℝ) ^ 2 * (5 / 3 * Real.log (t : ℝ) + 7 / 3)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k ∈ Finset.Icc 1 t,
          |R ((t : ℝ) / (k : ℝ)) - 2 / Real.pi ^ 2 * (((t : ℝ) / (k : ℝ)) ^ 3 * c)|
        ≤ ∑ k ∈ Finset.Icc 1 t,
            ((t : ℝ) ^ 2 * (5 / 3 * Real.log (t : ℝ) + 7 / 3)) * (1 / (k : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          obtain ⟨hk1, hkt⟩ := Finset.mem_Icc.mp hk
          have hkR1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          have h1le : 1 ≤ (t : ℝ) / (k : ℝ) :=
            (one_le_div (by positivity)).mpr (by exact_mod_cast hkt)
          have hlog_le : Real.log ((t : ℝ) / (k : ℝ)) ≤ Real.log (t : ℝ) :=
            Real.log_le_log (by linarith) (div_le_self (by positivity) hkR1)
          calc |R ((t : ℝ) / (k : ℝ)) - 2 / Real.pi ^ 2 * (((t : ℝ) / (k : ℝ)) ^ 3 * c)|
              ≤ ((t : ℝ) / (k : ℝ)) ^ 2 * (5 / 3 * Real.log ((t : ℝ) / (k : ℝ)) + 7 / 3) :=
                hR _ h1le
            _ ≤ ((t : ℝ) / (k : ℝ)) ^ 2 * (5 / 3 * Real.log (t : ℝ) + 7 / 3) := by gcongr
            _ = ((t : ℝ) ^ 2 * (5 / 3 * Real.log (t : ℝ) + 7 / 3)) * (1 / (k : ℝ) ^ 2) := by ring
      _ = ((t : ℝ) ^ 2 * (5 / 3 * Real.log (t : ℝ) + 7 / 3)) *
            ∑ k ∈ Finset.Icc 1 t, 1 / (k : ℝ) ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ ((t : ℝ) ^ 2 * (5 / 3 * Real.log (t : ℝ) + 7 / 3)) * 2 := by
          gcongr; exact sum_Icc_inv_sq_le_two t
      _ = 2 * ((t : ℝ) ^ 2 * (5 / 3 * Real.log (t : ℝ) + 7 / 3)) := by ring
  have h2 : |2 / Real.pi ^ 2 * ((t : ℝ) ^ 3 * c) *
        ((∑ k ∈ Finset.Icc 1 t, 1 / (k : ℝ) ^ 3) - (riemannZeta 3).re)| ≤ 1 / 4 * (t : ℝ) ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hpi : 2 / Real.pi ^ 2 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos Real.pi_pos) (by norm_num)]
      nlinarith [Real.two_le_pi]
    have hprod1 : 2 / Real.pi ^ 2 * ((t : ℝ) ^ 3 * c) ≤ 1 / 2 * (t : ℝ) ^ 3 :=
      mul_le_mul hpi (by nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ t) 3])
        (by positivity) (by norm_num)
    calc 2 / Real.pi ^ 2 * ((t : ℝ) ^ 3 * c) *
          |(∑ k ∈ Finset.Icc 1 t, 1 / (k : ℝ) ^ 3) - (riemannZeta 3).re|
        ≤ (1 / 2 * (t : ℝ) ^ 3) * (1 / (t : ℝ) ^ 2) :=
          mul_le_mul hprod1 (abs_sum_Icc_inv_cube_sub_zeta_three_le ht1)
            (abs_nonneg _) (by positivity)
      _ = 1 / 2 * (t : ℝ) := by
          have htne : (t : ℝ) ≠ 0 := by positivity
          field_simp
      _ ≤ 1 / 4 * (t : ℝ) ^ 2 := by nlinarith
  rw [hsplit]
  have htri := abs_add_le
    (∑ k ∈ Finset.Icc 1 t,
      (R ((t : ℝ) / (k : ℝ)) - 2 / Real.pi ^ 2 * (((t : ℝ) / (k : ℝ)) ^ 3 * c)))
    (2 / Real.pi ^ 2 * ((t : ℝ) ^ 3 * c) *
      ((∑ k ∈ Finset.Icc 1 t, 1 / (k : ℝ) ^ 3) - (riemannZeta 3).re))
  nlinarith [sq_nonneg (t : ℝ)]

/-- Uniform `O(t² log t)` bound for `(triangleVecSum t α).1` across all `t ≥ 2` and `0 ≤ α ≤ 1`. -/
theorem abs_triangleVecSum_fst_sub_le {t : ℕ} (ht : 2 ≤ t) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    |(triangleVecSum t α).1 -
        2 * (riemannZeta 3).re / Real.pi ^ 2 * ((t : ℝ) ^ 3 * α)| ≤
      11 * ((t : ℝ) ^ 2 * Real.log (t : ℝ)) := by
  rw [congrArg Prod.fst (triangleVecSum_eq_sum_primTriangleVecSum t α)]
  exact abs_sum_prim_sub_zeta_three_le ht hα0 hα1 _
    fun _ hu ↦ abs_primTriangleVecSum_fst_sub_le hα0 hα1 hu

/-- Uniform `O(t² log t)` bound for `(triangleVecSum t α).2` across all `t ≥ 2` and `0 ≤ α ≤ 1`. -/
theorem abs_triangleVecSum_snd_sub_le {t : ℕ} (ht : 2 ≤ t) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    |(triangleVecSum t α).2 -
        2 * (riemannZeta 3).re / Real.pi ^ 2 * ((t : ℝ) ^ 3 * α ^ 2 / 2)| ≤
      11 * ((t : ℝ) ^ 2 * Real.log (t : ℝ)) := by
  rw [congrArg Prod.snd (triangleVecSum_eq_sum_primTriangleVecSum t α),
    show (t : ℝ) ^ 3 * α ^ 2 / 2 = (t : ℝ) ^ 3 * (α ^ 2 / 2) by ring]
  refine abs_sum_prim_sub_zeta_three_le ht (by positivity) (by nlinarith)
    (fun u ↦ (primTriangleVecSum α u).2) fun u hu ↦ ?_
  rw [show u ^ 3 * (α ^ 2 / 2) = u ^ 3 * α ^ 2 / 2 by ring]
  exact abs_primTriangleVecSum_snd_sub_le hα0 hα1 hu

/-- Explicit `O(t² log t)` error bound for `horizPeriod t` when `2 ≤ t`. -/
theorem abs_horizPeriod_sub_le {t : ℕ} (ht : 2 ≤ t) :
    |(horizPeriod t : ℝ) - 2 * (riemannZeta 3).re / Real.pi ^ 2 * (t : ℝ) ^ 3| ≤
      11 * ((t : ℝ) ^ 2 * Real.log (t : ℝ)) := by
  have h := abs_triangleVecSum_fst_sub_le ht zero_le_one le_rfl
  rwa [triangleVecSum_one_fst, mul_one] at h

/-- Combined uniform asymptotic bound for `triangleVecSum t α` (`α ∈ [0, 1]`) and
`horizPeriod t`. -/
theorem exists_triangleVecSum_and_horizPeriod_sub_le :
    ∃ C > 0, ∀ t : ℕ, 2 ≤ t →
      (∀ α ∈ Set.Icc (0 : ℝ) 1,
        |(triangleVecSum t α).1 -
            2 * (riemannZeta 3).re / Real.pi ^ 2 * ((t : ℝ) ^ 3 * α)| ≤
          C * ((t : ℝ) ^ 2 * Real.log (t : ℝ)) ∧
        |(triangleVecSum t α).2 -
            2 * (riemannZeta 3).re / Real.pi ^ 2 * ((t : ℝ) ^ 3 * α ^ 2 / 2)| ≤
          C * ((t : ℝ) ^ 2 * Real.log (t : ℝ))) ∧
      |(horizPeriod t : ℝ) - 2 * (riemannZeta 3).re / Real.pi ^ 2 * (t : ℝ) ^ 3| ≤
        C * ((t : ℝ) ^ 2 * Real.log (t : ℝ)) :=
  ⟨11, by norm_num, fun _ ht ↦
    ⟨fun _ hα ↦ ⟨abs_triangleVecSum_fst_sub_le ht hα.1 hα.2,
      abs_triangleVecSum_snd_sub_le ht hα.1 hα.2⟩, abs_horizPeriod_sub_le ht⟩⟩

private lemma isBigO_nat_sq_log {f : ℕ → ℝ}
    (hf : ∀ t : ℕ, 2 ≤ t → |f t| ≤ 11 * ((t : ℝ) ^ 2 * Real.log (t : ℝ))) :
    Asymptotics.IsBigO Filter.atTop f (fun t : ℕ ↦ (t : ℝ) ^ 2 * Real.log (t : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 11 (Filter.eventually_atTop.mpr ⟨2, fun t ht ↦ ?_⟩)
  have htR : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hpos : 0 ≤ (t : ℝ) ^ 2 * Real.log (t : ℝ) :=
    mul_nonneg (sq_nonneg _) (Real.log_nonneg (by linarith))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpos]
  exact hf t ht

/-- Asymptotic `O(t² log t)` estimate for `(triangleVecSum t α).1` when `α ∈ [0, 1]`. -/
theorem triangleVecSum_fst_sub_isBigO {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    Asymptotics.IsBigO Filter.atTop
      (fun t : ℕ ↦ (triangleVecSum t α).1 -
        2 * (riemannZeta 3).re / Real.pi ^ 2 * ((t : ℝ) ^ 3 * α))
      (fun t : ℕ ↦ (t : ℝ) ^ 2 * Real.log (t : ℝ)) :=
  isBigO_nat_sq_log fun _ ht ↦ abs_triangleVecSum_fst_sub_le ht hα.1 hα.2

/-- Asymptotic `O(t² log t)` estimate for `(triangleVecSum t α).2` when `α ∈ [0, 1]`. -/
theorem triangleVecSum_snd_sub_isBigO {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    Asymptotics.IsBigO Filter.atTop
      (fun t : ℕ ↦ (triangleVecSum t α).2 -
        2 * (riemannZeta 3).re / Real.pi ^ 2 * ((t : ℝ) ^ 3 * α ^ 2 / 2))
      (fun t : ℕ ↦ (t : ℝ) ^ 2 * Real.log (t : ℝ)) :=
  isBigO_nat_sq_log fun _ ht ↦ abs_triangleVecSum_snd_sub_le ht hα.1 hα.2

/-- Asymptotic `O(t² log t)` estimate for `horizPeriod t`. -/
theorem horizPeriod_sub_isBigO :
    Asymptotics.IsBigO Filter.atTop
      (fun t : ℕ ↦ (horizPeriod t : ℝ) - 2 * (riemannZeta 3).re / Real.pi ^ 2 * (t : ℝ) ^ 3)
      (fun t : ℕ ↦ (t : ℝ) ^ 2 * Real.log (t : ℝ)) :=
  isBigO_nat_sq_log fun _ ht ↦ abs_horizPeriod_sub_le ht

/-- Convergence `(horizPeriod t : ℝ) / t³ → 2 ζ(3) / π²` as `t → ∞`. -/
theorem tendsto_horizPeriod_div_cube :
    Filter.Tendsto (fun t : ℕ ↦ (horizPeriod t : ℝ) / (t : ℝ) ^ 3) Filter.atTop
      (nhds (2 * (riemannZeta 3).re / Real.pi ^ 2)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  have hlog : Filter.Tendsto (fun t : ℕ ↦ 11 * (Real.log (t : ℝ) / (t : ℝ)))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun t : ℕ ↦ Real.log (t : ℝ) / (t : ℝ)) Filter.atTop (nhds 0) := by
      have h0 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        tendsto_natCast_atTop_atTop
      simpa [Function.comp_def] using h0
    simpa using h1.const_mul 11
  refine squeeze_zero_norm' (Filter.eventually_atTop.mpr ⟨2, fun t ht ↦ ?_⟩) hlog
  have htpos : (0 : ℝ) < (t : ℝ) := by positivity
  have ht3 : (0 : ℝ) < (t : ℝ) ^ 3 := by positivity
  rw [Real.norm_eq_abs, show (horizPeriod t : ℝ) / (t : ℝ) ^ 3 -
      2 * (riemannZeta 3).re / Real.pi ^ 2 =
      ((horizPeriod t : ℝ) - 2 * (riemannZeta 3).re / Real.pi ^ 2 * (t : ℝ) ^ 3) /
        (t : ℝ) ^ 3 by field_simp, abs_div, abs_of_pos ht3]
  exact (div_le_div_of_nonneg_right (abs_horizPeriod_sub_le ht) ht3.le).trans_eq (by field_simp)

/-- Asymptotic equivalence `horizPeriod t ~ (2 ζ(3) / π²) t³` as `t → ∞`. -/
theorem horizPeriod_isEquivalent :
    Asymptotics.IsEquivalent Filter.atTop (fun t : ℕ ↦ (horizPeriod t : ℝ))
      (fun t : ℕ ↦ 2 * (riemannZeta 3).re / Real.pi ^ 2 * (t : ℝ) ^ 3) := by
  set c : ℝ := 2 * (riemannZeta 3).re / Real.pi ^ 2
  have hc : c ≠ 0 := by
    have hz : 0 < (riemannZeta 3).re := zero_lt_one.trans one_lt_riemannZeta_three_re
    exact div_ne_zero (by positivity) (sq_pos_of_pos Real.pi_pos).ne'
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have h := tendsto_horizPeriod_div_cube.div_const c
    rw [div_self hc] at h
    refine h.congr' (Filter.eventually_atTop.mpr ⟨1, fun t _ ↦ ?_⟩)
    change (horizPeriod t : ℝ) / (t : ℝ) ^ 3 / c = (horizPeriod t : ℝ) / (c * (t : ℝ) ^ 3)
    rw [div_div, mul_comm _ c]
  · exact Filter.eventually_atTop.mpr ⟨1, fun t ht ↦
      mul_ne_zero hc (pow_ne_zero 3 (by exact_mod_cast (by omega : t ≠ 0)))⟩

/-! ### 4. Fundamental-Interval Vertical Bound between `gridParabola` and `refParabola` -/

private lemma exists_supportLine_zero_one_on_Icc {t : ℕ} (ht : 1 ≤ t) {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) (stripRight t 1)) :
    ∃ r ∈ slopeSet t, 0 ≤ r ∧ r ≤ 1 ∧ gridParabola t z = chainSupportLine t r z := by
  by_cases hz0 : z ≤ (t : ℝ) / 2
  · refine ⟨0, zero_mem_slopeSet ht, le_rfl, zero_le_one,
      gridParabola_eq_on_strip ht (zero_mem_slopeSet ht) ?_ ?_⟩
    · rw [stripLeft_def, chainLeftVertex_zero]; linarith [hz.1]
    · rw [stripRight_def, chainRightVertex_zero]; exact hz0
  · push Not at hz0
    rcases eq_or_lt_of_le hz.2 with rfl | hzlt
    · exact ⟨1, natCast_mem_slopeSet ht 1, zero_le_one, le_rfl, by
        simpa using gridParabola_eq_on_strip ht (natCast_mem_slopeSet ht 1)
          (stripLeft_le_stripRight t 1) le_rfl⟩
    · obtain ⟨r, hrS, hrL, hrR⟩ := exists_mem_strip ht z
      have hr0 : 0 ≤ r := by
        by_contra! hneg
        have hstep := congrArg Prod.fst (chainRightVertex_add_slopeIocFinset t hneg.le)
        dsimp at hstep
        have hsum : 0 ≤ ∑ u ∈ slopeIocFinset t r 0, ((slopeVector t u).1 : ℝ) :=
          Finset.sum_nonneg fun u _ ↦ by exact_mod_cast slopeVector_fst_nonneg t u
        rw [chainRightVertex_zero, ← stripRight_def] at hstep; linarith
      have hr1 : r ≤ 1 := by
        by_contra! hgt
        have hrmem : r ∈ slopeIocFinset t 1 r := mem_slopeIocFinset.mpr ⟨hrS, hgt, le_rfl⟩
        have hstep := congrArg Prod.fst (chainRightVertex_add_slopeIocFinset t hgt.le)
        dsimp at hstep
        have herase := Finset.add_sum_erase (slopeIocFinset t 1 r)
          (fun u ↦ ((slopeVector t u).1 : ℝ)) hrmem
        have hsum : 0 ≤ ∑ u ∈ (slopeIocFinset t 1 r).erase r, ((slopeVector t u).1 : ℝ) :=
          Finset.sum_nonneg fun u _ ↦ by exact_mod_cast slopeVector_fst_nonneg t u
        rw [stripLeft_def, chainLeftVertex_fst, hstep, ← stripRight_def] at hrL; linarith
      exact ⟨r, hrS, hr0, hr1, gridParabola_eq_on_strip ht hrS hrL hrR⟩

private lemma abs_gridParabola_sub_le_on_Icc_stripRight_one {t : ℕ} (ht : 1 ≤ t) {z₁ z₂ : ℝ}
    (hz₁ : z₁ ∈ Set.Icc (0 : ℝ) (stripRight t 1))
    (hz₂ : z₂ ∈ Set.Icc (0 : ℝ) (stripRight t 1)) :
    |gridParabola t z₁ - gridParabola t z₂| ≤ |z₁ - z₂| := by
  have hhalf : ∀ u v : ℝ, u ∈ Set.Icc (0 : ℝ) (stripRight t 1) →
      gridParabola t u - gridParabola t v ≤ |u - v| := fun u v hu ↦ by
    obtain ⟨r, hrS, hr0, hr1, hgu⟩ := exists_supportLine_zero_one_on_Icc ht hu
    have hgv := chainSupportLine_le_gridParabola ht hrS v
    have hrR0 : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr0
    have hrR1 : (r : ℝ) ≤ 1 := by exact_mod_cast hr1
    calc gridParabola t u - gridParabola t v
        ≤ chainSupportLine t r u - chainSupportLine t r v := by linarith
      _ = (r : ℝ) * (u - v) := by rw [chainSupportLine_apply, chainSupportLine_apply]; ring
      _ ≤ |(r : ℝ) * (u - v)| := le_abs_self _
      _ = (r : ℝ) * |u - v| := by rw [abs_mul, abs_of_nonneg hrR0]
      _ ≤ |u - v| := by nlinarith [abs_nonneg (u - v)]
  exact abs_sub_le_iff.mpr ⟨hhalf z₁ z₂ hz₁, abs_sub_comm z₁ z₂ ▸ hhalf z₂ z₁ hz₂⟩

private lemma exists_slope_chainRightVertex_eq_triangleVecSum {t : ℕ} (ht : 1 ≤ t) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ s ∈ slopeSet t, 0 ≤ s ∧ s ≤ 1 ∧
      chainRightVertex t s = ((t : ℝ) / 2 + (triangleVecSum t α).1, (triangleVecSum t α).2) := by
  let F : Finset ℚ := insert (0 : ℚ) ((slopeIocFinset t 0 1).filter fun r ↦ (r : ℝ) ≤ α)
  have h0F : (0 : ℚ) ∈ F := Finset.mem_insert_self _ _
  let s : ℚ := F.max' ⟨0, h0F⟩
  have hs0 : 0 ≤ s := Finset.le_max' F 0 h0F
  have hs_props : s ∈ slopeSet t ∧ s ≤ 1 ∧ (s : ℝ) ≤ α := by
    rcases Finset.mem_insert.mp (Finset.max'_mem F ⟨0, h0F⟩) with h0 | hsFilt
    · have hs_eq : s = 0 := h0
      rw [hs_eq]; exact ⟨zero_mem_slopeSet ht, zero_le_one, by simpa using hα0⟩
    · obtain ⟨hsIoc, hsα⟩ := Finset.mem_filter.mp hsFilt
      exact ⟨(mem_slopeIocFinset.mp hsIoc).1, (mem_slopeIocFinset.mp hsIoc).2.2, hsα⟩
  have hIoc : slopeIocFinset t 0 s = (slopeIocFinset t 0 1).filter (fun r : ℚ ↦ (r : ℝ) ≤ α) := by
    ext r; simp only [mem_slopeIocFinset, Finset.mem_filter]
    exact ⟨fun ⟨hrS, hr0, hrs⟩ ↦ ⟨⟨hrS, hr0, hrs.trans hs_props.2.1⟩,
        (Rat.cast_le.mpr hrs).trans hs_props.2.2⟩,
      fun ⟨⟨hrS, hr0, hr1⟩, hrα⟩ ↦ ⟨hrS, hr0, Finset.le_max' F r
        (Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨mem_slopeIocFinset.mpr ⟨hrS, hr0, hr1⟩, hrα⟩))⟩⟩
  refine ⟨s, hs_props.1, hs0, hs_props.2.1, ?_⟩
  rw [chainRightVertex_def]; simp only [hs0, ↓reduceIte, hIoc]
  have hvec := sum_filter_slopeIocFinset_slopeVector t hα1
  have hvec1 := congrArg Prod.fst hvec
  have hvec2 := congrArg Prod.snd hvec
  dsimp at hvec1 hvec2
  rw [hvec1, hvec2]

/-- Uniform `O(t² log t)` bound between `gridParabola t` and `refParabola t` on `[0, H_t]`. -/
theorem abs_gridParabola_sub_refParabola_le_on_Icc {t : ℕ} (ht : 2 ≤ t) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) (horizPeriod t : ℝ)) :
    |gridParabola t x - refParabola t x| ≤ 40 * ((t : ℝ) ^ 2 * Real.log (t : ℝ)) := by
  have ht1 : 1 ≤ t := by omega
  set H : ℝ := (horizPeriod t : ℝ)
  have hHpos : 0 < H := by dsimp [H]; exact_mod_cast horizPeriod_pos ht1
  set α : ℝ := x / H
  have hα0 : 0 ≤ α := div_nonneg hx.1 hHpos.le
  have hα1 : α ≤ 1 := (div_le_one hHpos).mpr hx.2
  have hx_eq : x = H * α := (mul_div_cancel₀ x hHpos.ne').symm
  have href : refParabola t x = H * (α ^ 2 / 2) := by
    rw [refParabola_apply, hx_eq, show (horizPeriod t : ℝ) = H from rfl]
    have hHne : H ≠ 0 := hHpos.ne'; field_simp
  obtain ⟨s, hsS, hs0, hs1, hvert⟩ := exists_slope_chainRightVertex_eq_triangleVecSum ht1 hα0 hα1
  set x₁ : ℝ := stripRight t s
  have hx₁_eq : x₁ = (t : ℝ) / 2 + (triangleVecSum t α).1 := by
    rw [show x₁ = (chainRightVertex t s).1 from stripRight_def t s, hvert]
  have hy₁_eq : gridParabola t x₁ = (triangleVecSum t α).2 := by
    rw [show x₁ = stripRight t s from rfl, gridParabola_stripRight ht1 hsS, hvert]
  have hx_mem : x ∈ Set.Icc (0 : ℝ) (stripRight t 1) := by
    refine ⟨hx.1, hx.2.trans ?_⟩
    rw [stripRight_one, show (horizPeriod t : ℝ) = H from rfl]
    linarith [show (0 : ℝ) ≤ (t : ℝ) / 2 by positivity]
  have hx₁_mem : x₁ ∈ Set.Icc (0 : ℝ) (stripRight t 1) := by
    have hs0' := congrArg Prod.fst (chainRightVertex_add_slopeIocFinset t hs0)
    have hs1' := congrArg Prod.fst (chainRightVertex_add_slopeIocFinset t hs1)
    dsimp at hs0' hs1'; rw [chainRightVertex_zero] at hs0'; dsimp at hs0'
    have hsum0 : 0 ≤ ∑ r ∈ slopeIocFinset t 0 s, ((slopeVector t r).1 : ℝ) :=
      Finset.sum_nonneg fun r _ ↦ by exact_mod_cast slopeVector_fst_nonneg t r
    have hsum1 : 0 ≤ ∑ r ∈ slopeIocFinset t s 1, ((slopeVector t r).1 : ℝ) :=
      Finset.sum_nonneg fun r _ ↦ by exact_mod_cast slopeVector_fst_nonneg t r
    rw [Set.mem_Icc, show x₁ = (chainRightVertex t s).1 from stripRight_def t s,
      show stripRight t 1 = (chainRightVertex t 1).1 from stripRight_def t 1]
    exact ⟨by linarith [show (0 : ℝ) ≤ (t : ℝ) / 2 by positivity], by linarith⟩
  have hlip := abs_gridParabola_sub_le_on_Icc_stripRight_one ht1 hx_mem hx₁_mem
  set L : ℝ := (t : ℝ) ^ 2 * Real.log (t : ℝ)
  set K : ℝ := 2 * (riemannZeta 3).re / Real.pi ^ 2 * (t : ℝ) ^ 3
  have hU1 : |(triangleVecSum t α).1 - K * α| ≤ 11 * L := by
    simpa [K, mul_assoc] using abs_triangleVecSum_fst_sub_le ht hα0 hα1
  have hU2 : |(triangleVecSum t α).2 - K * (α ^ 2 / 2)| ≤ 11 * L := by
    simpa [K, mul_assoc, mul_div_assoc] using abs_triangleVecSum_snd_sub_le ht hα0 hα1
  have hHK : |H - K| ≤ 11 * L := abs_horizPeriod_sub_le ht
  have htR2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hlog : 0.6931471803 < Real.log (t : ℝ) :=
    Real.log_two_gt_d9.trans_le (Real.log_le_log (by norm_num) htR2)
  have htL : (t : ℝ) / 2 ≤ L := by nlinarith [show 2 * (t : ℝ) ≤ (t : ℝ) ^ 2 by nlinarith]
  have hdx : |x - x₁| ≤ 23 * L := by
    rw [abs_sub_comm, hx₁_eq, hx_eq, show (t : ℝ) / 2 + (triangleVecSum t α).1 - H * α =
      (t : ℝ) / 2 + (((triangleVecSum t α).1 - K * α) + (K - H) * α) by ring]
    have h2 : |(K - H) * α| ≤ 11 * L := by
      rw [abs_mul, abs_sub_comm, abs_of_nonneg hα0]; nlinarith [abs_nonneg (H - K)]
    have ha1 := abs_add_le ((t : ℝ) / 2) (((triangleVecSum t α).1 - K * α) + (K - H) * α)
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (t : ℝ) / 2)] at ha1
    linarith [abs_add_le ((triangleVecSum t α).1 - K * α) ((K - H) * α)]
  have hdy : |gridParabola t x₁ - refParabola t x| ≤ 17 * L := by
    rw [hy₁_eq, href, show (triangleVecSum t α).2 - H * (α ^ 2 / 2) =
      ((triangleVecSum t α).2 - K * (α ^ 2 / 2)) + (K - H) * (α ^ 2 / 2) by ring]
    have h2 : |(K - H) * (α ^ 2 / 2)| ≤ 6 * L := by
      rw [abs_mul, abs_sub_comm, abs_of_nonneg (div_nonneg (sq_nonneg α) (by norm_num))]
      nlinarith [abs_nonneg (H - K), show α ^ 2 / 2 ≤ 1 / 2 by nlinarith]
    linarith [abs_add_le ((triangleVecSum t α).2 - K * (α ^ 2 / 2)) ((K - H) * (α ^ 2 / 2))]
  rw [show gridParabola t x - refParabola t x =
    (gridParabola t x - gridParabola t x₁) + (gridParabola t x₁ - refParabola t x) by ring]
  linarith [abs_add_le (gridParabola t x - gridParabola t x₁)
    (gridParabola t x₁ - refParabola t x)]

/-- Existential form of the fundamental-interval distance bound between `P_t` and `Π_t`. -/
theorem exists_abs_gridParabola_sub_refParabola_le_on_Icc :
    ∃ C > 0, ∀ t : ℕ, 2 ≤ t → ∀ x ∈ Set.Icc (0 : ℝ) (horizPeriod t : ℝ),
      |gridParabola t x - refParabola t x| ≤ C * ((t : ℝ) ^ 2 * Real.log (t : ℝ)) :=
  ⟨40, by norm_num, fun _ ht _ hx ↦ abs_gridParabola_sub_refParabola_le_on_Icc ht hx⟩

end Papers.arxiv_2402_15787
