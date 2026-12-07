module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abderrahman Baza, Mohamed Rossafi, Choonkil
   Park, "Stability of additive-quadratic functional equation in modular space",
   arXiv:2406.15436 (v1), https://arxiv.org/abs/2406.15436. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_15436.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Stability of the Additive-Quadratic Functional Equation in $\Delta_2$-Modular Spaces

Formalization of Section 3 (`Theorem 3.1` and `Corollary 3.2`) from `arXiv:2406.15436v1`
(*Stability of additive-quadratic functional equation in modular space*, by Abderrahman Baza,
Mohamed Rossafi, and Choonkil Park).

## Main declarations

- `Papers.arxiv_2406_15436.stability_delta2_left`: `delta2Phi` stability estimate
  (Equation `(3.5)`).
- `Papers.arxiv_2406_15436.stability_delta2_right`: `delta2Psi` stability estimate
  (Equation `(3.6)`).
- `Papers.arxiv_2406_15436.stability_delta2`: combined `min`-bound stability (`Theorem 3.1`).
- `Papers.arxiv_2406_15436.stability_delta2_rpow`: power-type corollary (`Corollary 3.2`,
  Equation `(3.7)`) for `r > Real.logb 2 (τ ^ 2 / 2)`, proved directly from `stability_delta2_left`.

## Source correspondence

- Equations `(3.4)`, `(3.5)` (`main.tex:390-482`): `stability_delta2_left`.
- Equation `(3.6)` (`main.tex:483-546`): `stability_delta2_right`.
- `Theorem 3.1` (`main.tex:364-563`): `stability_delta2`.
- `Corollary 3.2`, Equation `(3.7)` (`main.tex:565-586`): `stability_delta2_rpow`
  (`r > log₂(τ² / 2)` guarantees convergence of `delta2Phi` (Equation `(3.1)`), which already
  yields the claimed bound via Equation `(3.5)`).
-/

open scoped ENNReal

public section

namespace Papers.arxiv_2406_15436

private lemma subsingleton_existsUnique {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module ℝ Y] {ρ : FunctionModular ℝ Y} [Subsingleton ρ.space]
    (φ : X × X → ρ.space) (bound : X → X → ℝ) :
    ∃! A : X × X → ρ.space, IsAdditiveQuadratic A ∧
      ∀ x z : X, ρ ((φ (x, z) : Y) - (A (x, z) : Y)) ≤ ENNReal.ofReal (bound x z) :=
  ⟨fun _ ↦ 0, ⟨isAdditiveQuadratic_zero, fun x z ↦ by simp [Subsingleton.elim (φ (x, z)) 0]⟩,
    fun B _ ↦ funext fun p ↦ Subsingleton.elim (B p) 0⟩

private lemma smul_half_pow_comp {X : Type*} [AddCommGroup X] [Module ℝ X] (j n : ℕ) (x : X) :
    ((2⁻¹ : ℝ) ^ (j + 1)) • (((2⁻¹ : ℝ) ^ n) • x) = ((2⁻¹ : ℝ) ^ (n + j + 1)) • x := by
  rw [smul_smul, ← pow_add]; congr 2; ring

private lemma tau_pow_mul_ratio_pow (τ c : ℝ) (k n j : ℕ) (hcancel : (2 / τ) * c = τ ^ k) :
    τ ^ (k * n) * c ^ (j + 1) = (2 / τ) ^ n * c ^ (n + j + 1) := by
  rw [show n + j + 1 = n + (j + 1) by ring, pow_add c n (j + 1), ← mul_assoc ((2 / τ) ^ n),
    ← mul_pow, hcancel, ← pow_mul]

private lemma dyadic_coeff_eq {τ : ℝ} (hτ : τ ≠ 0) (k j : ℕ) :
    (2⁻¹ : ℝ) ^ (j + 1) * τ ^ ((k + 1) * j + 1) =
      (τ ^ k)⁻¹ * (τ ^ (k + 1) / 2) ^ (j + 1) := by
  refine mul_left_cancel₀ (pow_ne_zero k hτ) ?_
  calc
    τ ^ k * ((2⁻¹ : ℝ) ^ (j + 1) * τ ^ ((k + 1) * j + 1)) =
        (2⁻¹ : ℝ) ^ (j + 1) * (τ ^ (k + 1)) ^ (j + 1) := by
      rw [← pow_mul, show (k + 1) * (j + 1) = ((k + 1) * j + 1) + k by ring, pow_add]; ring
    _ = (τ ^ (k + 1) / 2) ^ (j + 1) := by rw [← mul_pow, div_eq_inv_mul]
    _ = τ ^ k * ((τ ^ k)⁻¹ * (τ ^ (k + 1) / 2) ^ (j + 1)) := by
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero k hτ), one_mul]

private lemma rho_pow_two_smul_ofReal_le {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    {ρ : FunctionModular ℝ Y} {τ : ℝ} (hΔ : ρ.HasDelta2 τ) (k : ℕ) {v : Y} (hv : v ∈ ρ.space)
    {b : ℝ} (hb : ρ v ≤ ENNReal.ofReal b) :
    ρ (((2 : ℝ) ^ k) • v) ≤ ENNReal.ofReal (τ ^ k * b) := by
  have hτ := hΔ.pos
  refine (ρ.hasDelta2_pow_two_real_smul_le hΔ k hv).trans ((mul_le_mul_right hb _).trans_eq ?_)
  rw [← ENNReal.ofReal_pow hτ.le, ← ENNReal.ofReal_mul (by positivity)]

private lemma rho_half_add_half_ofReal_le {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (ρ : FunctionModular ℝ Y) [ρ.IsConvex] {v₁ v₂ : Y} {b₁ b₂ : ℝ}
    (h₁ : ρ v₁ ≤ ENNReal.ofReal b₁) (h₂ : ρ v₂ ≤ ENNReal.ofReal b₂)
    (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    ρ ((1 / 2 : ℝ) • v₁ + (1 / 2 : ℝ) • v₂) ≤ ENNReal.ofReal ((1 / 2) * b₁ + (1 / 2) * b₂) := by
  refine ((ρ.real_smul_add_le_convex_of_add_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) v₁ v₂).trans
    (add_le_add (mul_le_mul_right h₁ _) (mul_le_mul_right h₂ _))).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]

private lemma sum_range_half_pow_le_one (n : ℕ) :
    ∑ j ∈ Finset.range n, (2⁻¹ : ℝ) ^ (j + 1) ≤ 1 := by
  have hsum : ∑ j ∈ Finset.range n, (2⁻¹ : ℝ) ^ (j + 1) = 1 - (2⁻¹ : ℝ) ^ n := by
    induction n with | zero => simp | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  linarith [show (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ n by positivity]

private lemma ofReal_const_mul_tendsto_zero {c : ℝ} {g : ℕ → ℝ≥0∞}
    (hg : Filter.Tendsto g Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal c * g n) Filter.atTop (nhds 0) := by
  simpa using ENNReal.Tendsto.const_mul hg (Or.inr ENNReal.ofReal_ne_top)

private lemma ofReal_tendsto_zero_of_tendsto_zero {g : ℕ → ℝ}
    (hg : Filter.Tendsto g Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal (g n)) Filter.atTop (nhds 0) := by
  simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hg

private lemma pow_mul_tsum_nat_add_tendsto_zero {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {f : ℕ → ℝ} (hf0 : ∀ j : ℕ, 0 ≤ f j) (hf : Summable f) :
    Filter.Tendsto (fun n : ℕ ↦ c ^ n * ∑' j : ℕ, f (n + j)) Filter.atTop (nhds 0) := by
  have htail : Filter.Tendsto (fun n : ℕ ↦ ∑' j : ℕ, f (n + j)) Filter.atTop (nhds 0) := by
    rw [show (fun n : ℕ ↦ ∑' j : ℕ, f (n + j)) =
        fun n : ℕ ↦ (∑' j : ℕ, f j) - ∑ j ∈ Finset.range n, f j by
      ext n; have := hf.sum_add_tsum_nat_add n; simp_rw [add_comm _ n] at this; linarith]
    simpa [sub_self] using (tendsto_const_nhds (x := ∑' j : ℕ, f j)).sub hf.tendsto_sum_tsum_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htail
    (fun n ↦ mul_nonneg (pow_nonneg hc0 n) (tsum_nonneg fun j ↦ hf0 (n + j))) fun n ↦ ?_
  simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ hc0 hc1) (tsum_nonneg fun j ↦ hf0 (n + j))

private lemma cauchySeq_of_tsum_sub_range_bound {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    {ρ : FunctionModular ℝ Y} {u : ℕ → Y} {C0 : ℝ} {f : ℕ → ℝ} (hf : Summable f)
    (hstep : ∀ m n : ℕ, m < n →
      ρ (u n - u m) ≤ ENNReal.ofReal (C0 * ((∑' l : ℕ, f l) - ∑ l ∈ Finset.range m, f l))) :
    ρ.IsCauchySeq u := by
  rw [ρ.isCauchySeq_iff_gt]; intro ε hε
  have hlim : Filter.Tendsto (fun m : ℕ ↦
      ENNReal.ofReal (C0 * ((∑' l : ℕ, f l) - ∑ l ∈ Finset.range m, f l)))
      Filter.atTop (nhds 0) := ofReal_tendsto_zero_of_tendsto_zero <| by
    simpa [sub_self] using (tendsto_const_nhds (x := C0)).mul
      ((tendsto_const_nhds (x := ∑' l : ℕ, f l)).sub hf.tendsto_sum_tsum_nat)
  rcases Filter.eventually_atTop.1 (hlim.eventually (Iio_mem_nhds hε)) with ⟨N, hN⟩
  exact ⟨N, fun m hm n hmn ↦ (hstep m n hmn).trans_lt (hN m hm)⟩

private lemma dyadic_scaled_telescope_bound {X Y : Type*} [AddCommGroup Y]
    [Module ℝ Y] {ρ : FunctionModular ℝ Y} [ρ.IsConvex] {τ : ℝ} (hΔ : ρ.HasDelta2 τ)
    (k : ℕ) (step : ℕ → X × X → X × X) (hstep0 : ∀ p, step 0 p = p)
    (hstep_succ : ∀ j p, step (j + 1) p = step 1 (step j p))
    {φ : X × X → ρ.space} {f_step a_side : X × X → ℝ}
    (hf_nn : ∀ p, 0 ≤ f_step p) (ha_nn : ∀ p, 0 ≤ a_side p)
    (honestep : ∀ p : X × X,
      ρ ((φ p : Y) - ((2 : ℝ) ^ k) • (φ (step 1 p) : Y)) ≤
        ENNReal.ofReal (f_step p * a_side p))
    {p0 c : ℝ} (hcoeff : ∀ j : ℕ, (2⁻¹ : ℝ) ^ (j + 1) * τ ^ ((k + 1) * j + 1) = p0 * c ^ (j + 1))
    (n : ℕ) (p : X × X) (ha_const : ∀ j : ℕ, a_side (step j p) = a_side p) :
    ρ ((φ p : Y) - ((2 : ℝ) ^ (k * n)) • (φ (step n p) : Y)) ≤
      ENNReal.ofReal (p0 * (∑ j ∈ Finset.range n, c ^ (j + 1) * f_step (step j p)) * a_side p) := by
  let u : ℕ → Y := fun j ↦ ((2 : ℝ) ^ (k * j)) • (φ (step j p) : Y)
  let d : ℕ → Y := fun j ↦ (φ (step j p) : Y) - ((2 : ℝ) ^ k) • (φ (step (j + 1) p) : Y)
  have hterm_eq : ∀ j : ℕ,
      ((2⁻¹ : ℝ) ^ (j + 1)) • (((2 : ℝ) ^ ((k + 1) * j + 1)) • d j) = u j - u (j + 1) := by
    intro j
    have hpow : (2⁻¹ : ℝ) ^ (j + 1) * (2 : ℝ) ^ ((k + 1) * j + 1) = (2 : ℝ) ^ (k * j) := by
      rw [show (k + 1) * j + 1 = (j + 1) + k * j by ring, pow_add (2 : ℝ) (j + 1) (k * j),
        ← mul_assoc ((2⁻¹ : ℝ) ^ (j + 1)), ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow,
        one_mul]
    rw [smul_smul, hpow]; dsimp only [u, d]; rw [smul_sub, smul_smul, ← pow_add, ← Nat.mul_succ]
  rw [← show ∑ j ∈ Finset.range n,
      ((2⁻¹ : ℝ) ^ (j + 1)) • (((2 : ℝ) ^ ((k + 1) * j + 1)) • d j) =
      (φ p : Y) - ((2 : ℝ) ^ (k * n)) • (φ (step n p) : Y) by
    simp_rw [hterm_eq]; rw [Finset.sum_range_sub' u n]; simp [u, hstep0]]
  refine (ρ.map_sum_real_smul_le (Finset.range n) (fun _ _ ↦ by positivity)
    (sum_range_half_pow_le_one n) _).trans
    ((Finset.sum_le_sum (g := fun j ↦
      ENNReal.ofReal (p0 * (c ^ (j + 1) * f_step (step j p)) * a_side p)) fun j _ ↦ ?_).trans_eq ?_)
  · have hsmul := rho_pow_two_smul_ofReal_le hΔ ((k + 1) * j + 1) (v := d j)
      (ρ.space.sub_mem (φ _).2 (ρ.space.smul_mem _ (φ _).2))
      (by simpa only [d, hstep_succ j p] using honestep (step j p))
    refine (mul_le_mul_right hsmul _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), ha_const j, ← mul_assoc, hcoeff j]; ring_nf
  · have hnn : ∀ j ∈ Finset.range n, 0 ≤ p0 * (c ^ (j + 1) * f_step (step j p)) * a_side p := by
      intro j _
      have h1 : 0 ≤ p0 * c ^ (j + 1) :=
        hcoeff j ▸ mul_nonneg (by positivity) (pow_nonneg hΔ.pos.le _)
      have h2 := mul_nonneg (mul_nonneg h1 (hf_nn (step j p))) (ha_nn p); linarith
    rw [← ENNReal.ofReal_sum_of_nonneg hnn, ← Finset.sum_mul, ← Finset.mul_sum]

private lemma rho_five_eighth_le {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (ρ : FunctionModular ℝ Y) [ρ.IsConvex] (v₀ v₁ v₂ v₃ v₄ : Y) :
    ρ ((1 / 8 : ℝ) • v₀ + (1 / 8 : ℝ) • v₁ + (1 / 8 : ℝ) • v₂ +
        (1 / 8 : ℝ) • v₃ + (1 / 8 : ℝ) • v₄) ≤
      ENNReal.ofReal (1 / 8) * ρ v₀ + ENNReal.ofReal (1 / 8) * ρ v₁ +
      ENNReal.ofReal (1 / 8) * ρ v₂ + ENNReal.ofReal (1 / 8) * ρ v₃ +
      ENNReal.ofReal (1 / 8) * ρ v₄ := by
  let v : Fin 5 → Y := ![v₀, v₁, v₂, v₃, v₄]
  simpa [v, Fin.sum_univ_five, add_assoc] using ρ.map_sum_real_smul_le
    (Finset.univ : Finset (Fin 5)) (w := fun _ ↦ (1 / 8 : ℝ))
    (fun _ _ ↦ by norm_num) (by simp; norm_num) v

private lemma addQuadDiff_eq_zero_of_seq {X Y : Type*} [AddCommGroup X]
    [AddCommGroup Y] [Module ℝ Y] {ρ : FunctionModular ℝ Y} [ρ.IsConvex]
    {τ : ℝ} (hΔ : ρ.HasDelta2 τ) {A : X × X → ρ.space} {seq : ℕ → X × X → ρ.space}
    (hlim : ∀ x z : X, ρ.Tendsto (fun n ↦ (seq n (x, z) : Y)) Filter.atTop (A (x, z) : Y))
    {x y z w : X}
    (hdiff : Filter.Tendsto (fun n ↦ ρ ((addQuadDiff (seq n) x y z w : ρ.space) : Y))
      Filter.atTop (nhds 0)) :
    addQuadDiff A x y z w = 0 := by
  have hbound : ∀ n : ℕ, ρ ((addQuadDiff A x y z w : ρ.space) : Y) ≤
      ENNReal.ofReal (1 / 8) *
        ρ ((2 : ℝ) ^ 3 • ((A (x + y, z + w) : Y) - (seq n (x + y, z + w) : Y))) +
      ENNReal.ofReal (1 / 8) *
        ρ ((2 : ℝ) ^ 3 • ((A (x - y, z - w) : Y) - (seq n (x - y, z - w) : Y))) +
      ENNReal.ofReal (1 / 8) * ρ ((2 : ℝ) ^ 4 • ((A (x, z) : Y) - (seq n (x, z) : Y))) +
      ENNReal.ofReal (1 / 8) * ρ ((2 : ℝ) ^ 4 • ((A (x, w) : Y) - (seq n (x, w) : Y))) +
      ENNReal.ofReal (1 / 8) * ρ ((2 : ℝ) ^ 3 • ((addQuadDiff (seq n) x y z w : ρ.space) : Y)) := by
    intro n
    rw [show ((addQuadDiff A x y z w : ρ.space) : Y) =
      (1 / 8 : ℝ) • ((2 : ℝ) ^ 3 • ((A (x + y, z + w) : Y) - (seq n (x + y, z + w) : Y))) +
      (1 / 8 : ℝ) • ((2 : ℝ) ^ 3 • ((A (x - y, z - w) : Y) - (seq n (x - y, z - w) : Y))) +
      (1 / 8 : ℝ) • (-((2 : ℝ) ^ 4 • ((A (x, z) : Y) - (seq n (x, z) : Y)))) +
      (1 / 8 : ℝ) • (-((2 : ℝ) ^ 4 • ((A (x, w) : Y) - (seq n (x, w) : Y)))) +
      (1 / 8 : ℝ) • ((2 : ℝ) ^ 3 • ((addQuadDiff (seq n) x y z w : ρ.space) : Y)) by
        simp only [addQuadDiff_def, Submodule.coe_add, Submodule.coe_sub,
          Submodule.coe_smul_of_tower]; module,
      ← ρ.map_neg ((2 : ℝ) ^ 4 • _), ← ρ.map_neg ((2 : ℝ) ^ 4 • _)]
    exact rho_five_eighth_le ρ _ _ _ _ _
  have ht_k : ∀ (k : ℕ) (u : ℕ → ρ.space),
      Filter.Tendsto (fun n ↦ ρ (u n : Y)) Filter.atTop (nhds 0) →
      Filter.Tendsto (fun n ↦ ENNReal.ofReal (1 / 8) * ρ ((2 : ℝ) ^ k • (u n : Y)))
        Filter.atTop (nhds 0) := fun k u hu ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ofReal_const_mul_tendsto_zero (c := (1 / 8) * τ ^ k) hu) (fun _ ↦ bot_le) fun n ↦ by
      refine ((mul_le_mul_right (ρ.hasDelta2_pow_two_real_smul_le hΔ k (u n).2) _)).trans_eq ?_
      rw [← ENNReal.ofReal_pow hΔ.pos.le k, ← mul_assoc,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 8)]
  have ht_pt : ∀ a b : X, Filter.Tendsto
      (fun n : ℕ ↦ ρ ((A (a, b) - seq n (a, b) : ρ.space) : Y)) Filter.atTop (nhds 0) :=
    fun a b ↦ by simpa only [Submodule.coe_sub, ρ.map_sub_rev] using (ρ.tendsto_iff).1 (hlim a b)
  have hsum_lim :=
    ((((ht_k 3 (fun n ↦ A (x + y, z + w) - seq n (x + y, z + w)) (ht_pt (x + y) (z + w))).add
      (ht_k 3 (fun n ↦ A (x - y, z - w) - seq n (x - y, z - w)) (ht_pt (x - y) (z - w)))).add
      (ht_k 4 (fun n ↦ A (x, z) - seq n (x, z)) (ht_pt x z))).add
      (ht_k 4 (fun n ↦ A (x, w) - seq n (x, w)) (ht_pt x w))).add
      (ht_k 3 (fun n ↦ addQuadDiff (seq n) x y z w) hdiff)
  rw [add_zero, add_zero, add_zero, add_zero] at hsum_lim
  exact Submodule.coe_eq_zero.1
    ((ρ.map_eq_zero_iff _).1 (nonpos_iff_eq_zero.1 (ge_of_tendsto' hsum_lim hbound)))

private lemma pass_to_limit_bound {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    {ρ : FunctionModular ℝ Y} [ρ.IsConvex] {τ : ℝ} (hΔ : ρ.HasDelta2 τ)
    {u : ℕ → ρ.space} {a b : ρ.space}
    (hlim : ρ.Tendsto (fun n : ℕ ↦ (u n : Y)) Filter.atTop (b : Y))
    {M : ℝ} (htele : ∀ n : ℕ, ρ ((a : Y) - (u n : Y)) ≤ ENNReal.ofReal (2 * M / τ)) :
    ρ ((a : Y) - (b : Y)) ≤ ENNReal.ofReal M := by
  have hbound : ∀ n : ℕ, ρ ((a : Y) - (b : Y)) ≤
      ENNReal.ofReal M + ENNReal.ofReal ((1 / 2) * τ) * ρ ((u n : Y) - (b : Y)) := fun n ↦ by
    rw [show (a : Y) - (b : Y) =
      (1 / 2 : ℝ) • ((2 : ℝ) • ((a : Y) - (u n : Y))) +
      (1 / 2 : ℝ) • ((2 : ℝ) • ((u n : Y) - (b : Y))) by module]
    have h1 : ρ ((2 : ℝ) • ((a : Y) - (u n : Y))) ≤ ENNReal.ofReal (τ * (2 * M / τ)) := by
      simpa only [pow_one] using
        rho_pow_two_smul_ofReal_le hΔ 1 (ρ.space.sub_mem a.2 (u n).2) (htele n)
    refine ((ρ.real_smul_add_le_convex_of_add_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) _ _).trans
      (add_le_add (mul_le_mul_right h1 _)
        (mul_le_mul_right (hΔ.two_real_smul_le (ρ.space.sub_mem (u n).2 b.2)) _))).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      show (1 / 2) * (τ * (2 * M / τ)) = M by field_simp [hΔ.pos.ne'],
      ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have htail : Filter.Tendsto (fun n : ℕ ↦
      ENNReal.ofReal M + ENNReal.ofReal ((1 / 2) * τ) * ρ ((u n : Y) - (b : Y)))
      Filter.atTop (nhds (ENNReal.ofReal M)) := by
    simpa using Filter.Tendsto.add tendsto_const_nhds
      (ofReal_const_mul_tendsto_zero (c := (1 / 2) * τ) ((ρ.tendsto_iff).1 hlim))
  exact ge_of_tendsto' htail hbound

private lemma unique_of_dyadic_scaling {X Y : Type*} [AddCommGroup Y]
    [Module ℝ Y] {ρ : FunctionModular ℝ Y} [ρ.IsConvex] {τ : ℝ} (hΔ : ρ.HasDelta2 τ)
    (k : ℕ) (step : ℕ → X × X → X × X) (bnd : X × X → ℝ) (hbnd : ∀ p : X × X, 0 ≤ bnd p)
    {φ A B : X × X → ρ.space}
    (hscaleA : ∀ (n : ℕ) (p : X × X), (A p : Y) = ((2 : ℝ) ^ (k * n)) • (A (step n p) : Y))
    (hscaleB : ∀ (n : ℕ) (p : X × X), (B p : Y) = ((2 : ℝ) ^ (k * n)) • (B (step n p) : Y))
    (hboundA : ∀ p : X × X, ρ ((φ p : Y) - (A p : Y)) ≤ ENNReal.ofReal (bnd p))
    (hboundB : ∀ p : X × X, ρ ((φ p : Y) - (B p : Y)) ≤ ENNReal.ofReal (bnd p))
    (hlim : ∀ p : X × X,
      Filter.Tendsto (fun n : ℕ ↦ τ ^ (k * n + 1) * bnd (step n p)) Filter.atTop (nhds 0)) :
    B = A := by
  have hτ : 0 < τ := hΔ.pos; ext p
  have hdiff_le : ∀ n : ℕ, ρ ((A p : Y) - (B p : Y)) ≤
      ENNReal.ofReal (τ ^ (k * n + 1) * bnd (step n p)) := by
    intro n
    rw [show (A p : Y) - (B p : Y) =
      (1 / 2 : ℝ) • (((2 : ℝ) ^ (k * n + 1)) • ((A (step n p) : Y) - (φ (step n p) : Y))) +
      (1 / 2 : ℝ) • (((2 : ℝ) ^ (k * n + 1)) • ((φ (step n p) : Y) - (B (step n p) : Y))) by
        rw [hscaleA n p, hscaleB n p, pow_succ', mul_smul]; module]
    refine (rho_half_add_half_ofReal_le ρ
      (rho_pow_two_smul_ofReal_le hΔ (k * n + 1) (ρ.space.sub_mem (A _).2 (φ _).2)
        (by rw [ρ.map_sub_rev]; exact hboundA _))
      (rho_pow_two_smul_ofReal_le hΔ (k * n + 1) (ρ.space.sub_mem (φ _).2 (B _).2) (hboundB _))
      (mul_nonneg (by positivity) (hbnd _)) (mul_nonneg (by positivity) (hbnd _))).trans_eq
      (congrArg ENNReal.ofReal (by ring))
  exact (sub_eq_zero.1 ((ρ.map_eq_zero_iff _).1 (nonpos_iff_eq_zero.1
    (ge_of_tendsto' (ofReal_tendsto_zero_of_tendsto_zero (hlim p)) hdiff_le)))).symm

private theorem stability_delta2_dyadic {X Y : Type*} [AddCommGroup X]
    [AddCommGroup Y] [Module ℝ Y] {ρ : FunctionModular ℝ Y} [ρ.IsConvex]
    (hComp : ρ.IsCompleteSpace) {τ : ℝ} (hΔ : ρ.HasDelta2 τ)
    (k : ℕ) (step : ℕ → X × X → X × X) (hstep0 : ∀ p, step 0 p = p)
    (hstep_succ : ∀ j p, step (j + 1) p = step 1 (step j p))
    (hstep_add : ∀ (a b : ℕ) (q : X × X), step (a + b) q = step b (step a q))
    {φ : X × X → ρ.space} (hφ0z : ∀ z : X, φ (0, z) = 0) (hφx0 : ∀ x : X, φ (x, 0) = 0)
    (hstep0z : ∀ (n : ℕ) (z : X), (step n (0, z)).1 = 0)
    (hstepx0 : ∀ (n : ℕ) (x : X), (step n (x, 0)).2 = 0)
    {p0 c : ℝ} (hp0 : 0 ≤ p0) (hc : 0 ≤ c)
    {f_step a_side bnd c_lim : X × X → ℝ}
    (hf_nn : ∀ p, 0 ≤ f_step p) (ha_nn : ∀ p, 0 ≤ a_side p) (hbnd_nn : ∀ p, 0 ≤ bnd p)
    (ha_const : ∀ (m : ℕ) (p : X × X), a_side (step m p) = a_side p)
    (hf_sum : ∀ p : X × X, Summable (fun j : ℕ ↦ c ^ (j + 1) * f_step (step j p)))
    (honestep : ∀ p : X × X,
      ρ ((φ p : Y) - ((2 : ℝ) ^ k) • (φ (step 1 p) : Y)) ≤
        ENNReal.ofReal (f_step p * a_side p))
    (hcoeff : ∀ j : ℕ, (2⁻¹ : ℝ) ^ (j + 1) * τ ^ ((k + 1) * j + 1) = p0 * c ^ (j + 1))
    (hbound_rel : ∀ p : X × X,
      p0 * (∑' j : ℕ, c ^ (j + 1) * f_step (step j p)) * a_side p ≤ 2 * bnd p / τ)
    (hshift_term : ∀ (p : X × X) (m j : ℕ),
      τ ^ (k * m) * (c ^ (j + 1) * f_step (step j (step m p))) =
        (2 / τ) ^ m * (c ^ (m + j + 1) * f_step (step (m + j) p)))
    (htail_rel : ∀ (p : X × X) (n : ℕ),
      τ ^ (k * n + 1) * bnd (step n p) =
        c_lim p * ((2 / τ) ^ n * ∑' j : ℕ, c ^ (n + j + 1) * f_step (step (n + j) p)))
    (hscale_M : ∀ M : X × X → ρ.space, IsAdditiveQuadratic M →
      ∀ (n : ℕ) (p : X × X), (M p : Y) = ((2 : ℝ) ^ (k * n)) • (M (step n p) : Y))
    (hdiff_tendsto : ∀ x y z w : X,
      Filter.Tendsto
        (fun n : ℕ ↦
          ρ ((addQuadDiff (fun q ↦ ((2 : ℝ) ^ (k * n)) • φ (step n q)) x y z w : ρ.space) : Y))
        Filter.atTop (nhds 0)) :
    ∃! A : X × X → ρ.space, IsAdditiveQuadratic A ∧
      ∀ x z : X, ρ ((φ (x, z) : Y) - (A (x, z) : Y)) ≤ ENNReal.ofReal (bnd (x, z)) := by
  by_cases hsub : Subsingleton ρ.space
  · exact @subsingleton_existsUnique X Y _ _ _ ρ hsub φ (fun x z ↦ bnd (x, z))
  have : Nontrivial ρ.space := not_subsingleton_iff_nontrivial.1 hsub
  have hτ : 0 < τ := hΔ.pos
  have hτ2 : 2 ≤ τ := ρ.hasDelta2_two_le_of_nontrivial hΔ
  let seq : ℕ → X × X → ρ.space := fun n p ↦ ((2 : ℝ) ^ (k * n)) • φ (step n p)
  have htele : ∀ (n : ℕ) (p : X × X), ρ ((φ p : Y) - (seq n p : Y)) ≤
      ENNReal.ofReal (p0 * (∑ j ∈ Finset.range n, c ^ (j + 1) * f_step (step j p)) * a_side p) :=
    fun n p ↦ dyadic_scaled_telescope_bound hΔ k step hstep0 hstep_succ hf_nn ha_nn
      honestep hcoeff n p (fun j ↦ ha_const j p)
  have hlim_ex : ∀ p : X × X, ∃ a : ρ.space,
      ρ.Tendsto (fun n : ℕ ↦ (seq n p : Y)) Filter.atTop (a : Y) := by
    intro p; let g : ℕ → ℝ := fun j ↦ c ^ (j + 1) * f_step (step j p)
    have hg_nn : ∀ j : ℕ, 0 ≤ g j := fun j ↦ mul_nonneg (pow_nonneg hc _) (hf_nn _)
    have hcauchy : ρ.IsCauchySeq (fun n : ℕ ↦ (seq n p : Y)) := by
      refine cauchySeq_of_tsum_sub_range_bound (C0 := p0 * a_side p) (hf_sum p) fun m n hmn ↦ ?_
      rw [show (seq n p : Y) - (seq m p : Y) =
        -(((2 : ℝ) ^ (k * m)) • ((φ (step m p) : Y) - (seq (n - m) (step m p) : Y))) by
          conv_lhs => rw [(Nat.add_sub_of_le hmn.le).symm]
          dsimp only [seq]; rw [hstep_add m (n - m), mul_add, pow_add]
          simp only [Submodule.coe_smul_of_tower, smul_sub, smul_smul]; abel, ρ.map_neg]
      have hsum_eq : τ ^ (k * m) *
          (p0 * (∑ j ∈ Finset.range (n - m), c ^ (j + 1) * f_step (step j (step m p))) *
            a_side (step m p)) =
          p0 * (2 / τ) ^ m * (∑ j ∈ Finset.range (n - m), g (m + j)) * a_side p := by
        rw [ha_const m p, ← mul_assoc (τ ^ (k * m)), mul_left_comm (τ ^ (k * m)) p0, Finset.mul_sum]
        simp_rw [hshift_term p m]; rw [← Finset.mul_sum]; ring
      have hsum_le : ∑ j ∈ Finset.range (n - m), g (m + j) ≤
          (∑' l : ℕ, g l) - ∑ l ∈ Finset.range m, g l := by
        have hle := ((hf_sum p).comp_injective (add_right_injective m)).sum_le_tsum
          (Finset.range (n - m)) (fun j _ ↦ hg_nn (m + j))
        have hadd : (∑ i ∈ Finset.range m, g i) + ∑' i : ℕ, g (m + i) = ∑' i : ℕ, g i := by
          simpa only [add_comm] using (hf_sum p).sum_add_tsum_nat_add m
        linarith
      have hpow1 : (2 / τ) ^ m ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hτ).2 hτ2)
      have ha_p : 0 ≤ a_side p := ha_nn p
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (n - m), g (m + j) :=
        Finset.sum_nonneg fun j _ ↦ hg_nn (m + j)
      refine (rho_pow_two_smul_ofReal_le hΔ (k * m)
        (ρ.space.sub_mem (φ _).2 (seq (n - m) _).2)
        (htele (n - m) (step m p))).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hsum_eq]
      exact (by gcongr : p0 * (2 / τ) ^ m * (∑ j ∈ Finset.range (n - m), g (m + j)) *
        a_side p ≤ p0 * 1 * ((∑' l : ℕ, g l) - ∑ l ∈ Finset.range m, g l) * a_side p).trans_eq
        (by ring)
    rcases hComp (fun n : ℕ ↦ (seq n p : Y)) (fun n ↦ (seq n p).2) hcauchy with ⟨a, hm, hl⟩
    exact ⟨⟨a, hm⟩, hl⟩
  choose A hA_lim using hlim_ex
  have hA_bound : ∀ x z : X, ρ ((φ (x, z) : Y) - (A (x, z) : Y)) ≤ ENNReal.ofReal (bnd (x, z)) := by
    intro x z; refine pass_to_limit_bound hΔ (hA_lim (x, z)) fun n ↦ ?_
    have hsum_le := (hf_sum (x, z)).sum_le_tsum (Finset.range n)
      (fun j _ ↦ mul_nonneg (pow_nonneg hc _) (hf_nn _))
    have ha_p : 0 ≤ a_side (x, z) := ha_nn (x, z)
    exact (htele n (x, z)).trans (ENNReal.ofReal_le_ofReal
      ((by gcongr : p0 * (∑ j ∈ Finset.range n, c ^ (j + 1) * f_step (step j (x, z))) *
        a_side (x, z) ≤ p0 * (∑' j : ℕ, c ^ (j + 1) * f_step (step j (x, z))) *
        a_side (x, z)).trans (hbound_rel (x, z))))
  have hA_aq : IsAdditiveQuadratic A := by
    refine IsAddQuadEq.isAdditiveQuadratic
      ((isAddQuadEq_iff _).2 ⟨fun z ↦ ?_, fun x ↦ ?_, fun x y z w ↦ ?_⟩)
    · have hl := hA_lim (0, z)
      rw [show (fun n : ℕ ↦ (seq n (0, z) : Y)) = fun _ ↦ 0 by
        ext n; dsimp only [seq]
        rw [← Prod.mk.eta (p := step n (0, z)), hstep0z n z, hφ0z, smul_zero,
          ZeroMemClass.coe_zero]] at hl
      exact Submodule.coe_eq_zero.1 (ρ.tendsto_unique hl (ρ.tendsto_const Filter.atTop 0))
    · have hl := hA_lim (x, 0)
      rw [show (fun n : ℕ ↦ (seq n (x, 0) : Y)) = fun _ ↦ 0 by
        ext n; dsimp only [seq]
        rw [← Prod.mk.eta (p := step n (x, 0)), hstepx0 n x, hφx0, smul_zero,
          ZeroMemClass.coe_zero]] at hl
      exact Submodule.coe_eq_zero.1 (ρ.tendsto_unique hl (ρ.tendsto_const Filter.atTop 0))
    · exact addQuadDiff_eq_zero_of_seq hΔ (fun a b ↦ hA_lim (a, b)) (hdiff_tendsto x y z w)
  refine ⟨A, ⟨hA_aq, hA_bound⟩, fun B ⟨hB_aq, hB_bound⟩ ↦
    unique_of_dyadic_scaling hΔ k step bnd hbnd_nn (hscale_M A hA_aq) (hscale_M B hB_aq)
      (fun p ↦ hA_bound p.1 p.2) (fun p ↦ hB_bound p.1 p.2) fun p ↦ ?_⟩
  rw [funext (htail_rel p)]
  simpa using (tendsto_const_nhds (x := c_lim p)).mul (pow_mul_tsum_nat_add_tendsto_zero
    (by positivity) ((div_le_one hτ).2 hτ2) (fun j ↦ mul_nonneg (pow_nonneg hc _) (hf_nn _))
    (hf_sum p))

private lemma addQuadDiff_smul_left_eq {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] {ρ : FunctionModular ℝ Y} (φ : X × X → ρ.space)
    (n : ℕ) (x y z w : X) :
    ((addQuadDiff (fun q ↦ ((2 : ℝ) ^ (1 * n)) • φ (((2⁻¹ : ℝ) ^ n) • q.1, q.2))
      x y z w : ρ.space) : Y) = ((2 : ℝ) ^ n) •
      ((addQuadDiff φ (((2⁻¹ : ℝ) ^ n) • x) (((2⁻¹ : ℝ) ^ n) • y) z w : ρ.space) : Y) := by
  simp only [addQuadDiff_def, one_mul, smul_add, smul_sub, Submodule.coe_add, Submodule.coe_sub,
    Submodule.coe_smul_of_tower]; module

private lemma addQuadDiff_smul_right_eq {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] {ρ : FunctionModular ℝ Y} (φ : X × X → ρ.space)
    (n : ℕ) (x y z w : X) :
    ((addQuadDiff (fun q ↦ ((2 : ℝ) ^ (2 * n)) • φ (q.1, ((2⁻¹ : ℝ) ^ n) • q.2))
      x y z w : ρ.space) : Y) = ((2 : ℝ) ^ (2 * n)) •
      ((addQuadDiff φ x y (((2⁻¹ : ℝ) ^ n) • z) (((2⁻¹ : ℝ) ^ n) • w) : ρ.space) : Y) := by
  simp only [addQuadDiff_def, smul_add, smul_sub, Submodule.coe_add, Submodule.coe_sub,
    Submodule.coe_smul_of_tower]; module

private lemma scale_left_of_isAdditiveQuadratic {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] {ρ : FunctionModular ℝ Y} {M : X × X → ρ.space}
    (hM : IsAdditiveQuadratic M) (n : ℕ) (x z : X) :
    (M (x, z) : Y) = ((2 : ℝ) ^ n) • (M (((2⁻¹ : ℝ) ^ n) • x, z) : Y) := by
  have h := congrArg (fun u : ρ.space ↦ ((2 : ℝ) ^ n) • (u : Y))
    (hM.map_pow_two_inv_smul_left n x z)
  simp only [Submodule.coe_smul_of_tower, smul_smul, ← mul_pow] at h
  rw [mul_inv_cancel₀ two_ne_zero, one_pow, one_smul] at h; exact h.symm

/-- Existence, uniqueness, and `delta2Phi` modular error estimate (Equation `(3.5)`) for the
additive-quadratic approximation obtained from `2 ^ n • φ (2⁻¹ ^ n • x, z)`. -/
theorem stability_delta2_left {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] {ρ : FunctionModular ℝ Y} [ρ.IsConvex]
    (hComp : ρ.IsCompleteSpace) {τ : ℝ} (hΔ : ρ.HasDelta2 τ)
    {α : X × X → ℝ} (hα_nonneg : ∀ p : X × X, 0 ≤ α p)
    (hα_sum : ∀ x y : X,
      Summable (fun j : ℕ ↦
        (τ ^ 2 / 2) ^ (j + 1) * α (((2⁻¹ : ℝ) ^ (j + 1)) • x, ((2⁻¹ : ℝ) ^ (j + 1)) • y)))
    (hα_lim : ∀ x y : X,
      Filter.Tendsto
        (fun n : ℕ ↦ τ ^ n * α (((2⁻¹ : ℝ) ^ n) • x, ((2⁻¹ : ℝ) ^ n) • y))
        Filter.atTop (nhds 0))
    {φ : X × X → ρ.space} (hφ0z : ∀ z : X, φ (0, z) = 0) (hφx0 : ∀ x : X, φ (x, 0) = 0)
    (hφ_bound : ∀ x y z w : X,
      ρ ((addQuadDiff φ x y z w : ρ.space) : Y) ≤ ENNReal.ofReal (α (x, y) * α (z, w))) :
    ∃! A : X × X → ρ.space, IsAdditiveQuadratic A ∧
      ∀ x z : X, ρ ((φ (x, z) : Y) - (A (x, z) : Y)) ≤
        ENNReal.ofReal ((1 / 2) * delta2Phi τ α x x * α (z, 0)) := by
  have hτ : 0 < τ := hΔ.pos
  refine stability_delta2_dyadic hComp hΔ 1 (fun m p ↦ (((2⁻¹ : ℝ) ^ m) • p.1, p.2))
    (fun p ↦ by simp) (fun j p ↦ by simp [pow_succ', mul_smul])
    (fun a b q ↦ by simp [pow_add, mul_smul, add_comm a b])
    hφ0z hφx0 (fun n z ↦ by simp) (fun n x ↦ rfl)
    (p0 := τ⁻¹) (c := τ ^ 2 / 2) (by positivity) (by positivity)
    (f_step := fun q ↦ α ((2⁻¹ : ℝ) • q.1, (2⁻¹ : ℝ) • q.1))
    (a_side := fun q ↦ α (q.2, 0))
    (bnd := fun q ↦ (1 / 2) * delta2Phi τ α q.1 q.1 * α (q.2, 0))
    (c_lim := fun q ↦ (τ / 2) * α (q.2, 0))
    (fun _ ↦ hα_nonneg _) (fun _ ↦ hα_nonneg _)
    (fun q ↦ mul_nonneg (mul_nonneg (by norm_num) (delta2Phi_nonneg hα_nonneg _ _)) (hα_nonneg _))
    (fun _ _ ↦ rfl) (fun q ↦ by simpa only [← mul_smul, ← pow_succ'] using hα_sum q.1 q.1)
    (fun ⟨a, b⟩ ↦ by
      have h := hφ_bound ((2⁻¹ : ℝ) • a) ((2⁻¹ : ℝ) • a) b 0
      rwa [show ((addQuadDiff φ ((2⁻¹ : ℝ) • a) ((2⁻¹ : ℝ) • a) b 0 : ρ.space) : Y) =
          (φ (a, b) : Y) - ((2 : ℝ) ^ 1) • (φ (((2⁻¹ : ℝ) ^ 1) • a, b) : Y) by
        simp only [addQuadDiff_def,
          show (2⁻¹ : ℝ) • a + (2⁻¹ : ℝ) • a = a by rw [← add_smul]; norm_num, sub_self,
          add_zero, sub_zero, hφ0z, hφx0, pow_one, Submodule.coe_sub,
          Submodule.coe_smul_of_tower, smul_zero]] at h)
    (fun j ↦ by simpa only [pow_one] using dyadic_coeff_eq hτ.ne' 1 j)
    (fun ⟨x, z⟩ ↦ by
      have heq : 2 * ((1 / 2) * delta2Phi τ α x x * α (z, 0)) / τ =
          τ⁻¹ * delta2Phi τ α x x * α (z, 0) := by field_simp [hτ.ne']
      rw [delta2Phi_def] at heq ⊢; simpa only [← mul_smul, ← pow_succ'] using heq.ge)
    (fun ⟨x, z⟩ m j ↦ by
      have hpow := tau_pow_mul_ratio_pow τ (τ ^ 2 / 2) 1 m j (by rw [pow_one]; field_simp [hτ.ne'])
      simp only [smul_smul, ← pow_add, add_comm]; rw [← mul_assoc, hpow, mul_assoc])
    (fun ⟨x, z⟩ n ↦ by
      rw [delta2Phi_def, one_mul, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_right,
        ← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun j ↦ ?_
      have hpow := tau_pow_mul_ratio_pow τ (τ ^ 2 / 2) 1 n j (by rw [pow_one]; field_simp [hτ.ne'])
      simp only [one_mul] at hpow
      rw [smul_half_pow_comp, smul_smul, ← pow_succ', pow_succ', ← mul_assoc (τ * τ ^ n),
        mul_left_comm (τ * τ ^ n) (1 / 2), mul_assoc τ (τ ^ n), ← mul_assoc (τ ^ n), hpow]; ring)
    (fun _ hM n ⟨x, z⟩ ↦ by simpa only [one_mul] using scale_left_of_isAdditiveQuadratic hM n x z)
    fun x y z w ↦ ?_
  have hdiff_le : ∀ n : ℕ,
      ρ ((addQuadDiff (fun q ↦ ((2 : ℝ) ^ (1 * n)) • φ (((2⁻¹ : ℝ) ^ n) • q.1, q.2))
        x y z w : ρ.space) : Y) ≤
      ENNReal.ofReal (τ ^ n * α (((2⁻¹ : ℝ) ^ n) • x, ((2⁻¹ : ℝ) ^ n) • y) * α (z, w)) := fun n ↦ by
    rw [addQuadDiff_smul_left_eq, mul_assoc]
    exact rho_pow_two_smul_ofReal_le hΔ n (addQuadDiff φ _ _ _ _).2 (hφ_bound _ _ _ _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (ofReal_tendsto_zero_of_tendsto_zero (by simpa using (hα_lim x y).mul_const (α (z, w))))
    (fun _ ↦ bot_le) hdiff_le

/-- Existence, uniqueness, and `delta2Psi` modular error estimate (Equation `(3.6)`) for the
additive-quadratic approximation obtained from `4 ^ n • φ (x, 2⁻¹ ^ n • z)`. -/
theorem stability_delta2_right {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] {ρ : FunctionModular ℝ Y} [ρ.IsConvex]
    (hComp : ρ.IsCompleteSpace) {τ : ℝ} (hΔ : ρ.HasDelta2 τ)
    {α : X × X → ℝ} (hα_nonneg : ∀ p : X × X, 0 ≤ α p)
    (hα_sum : ∀ x y : X,
      Summable (fun j : ℕ ↦
        (τ ^ 3 / 2) ^ (j + 1) * α (((2⁻¹ : ℝ) ^ (j + 1)) • x, ((2⁻¹ : ℝ) ^ (j + 1)) • y)))
    (hα_lim : ∀ x y : X,
      Filter.Tendsto
        (fun n : ℕ ↦ τ ^ (2 * n) * α (((2⁻¹ : ℝ) ^ n) • x, ((2⁻¹ : ℝ) ^ n) • y))
        Filter.atTop (nhds 0))
    {φ : X × X → ρ.space} (hφ0z : ∀ z : X, φ (0, z) = 0) (hφx0 : ∀ x : X, φ (x, 0) = 0)
    (hφ_bound : ∀ x y z w : X,
      ρ ((addQuadDiff φ x y z w : ρ.space) : Y) ≤ ENNReal.ofReal (α (x, y) * α (z, w))) :
    ∃! C : X × X → ρ.space, IsAdditiveQuadratic C ∧
      ∀ x z : X, ρ ((φ (x, z) : Y) - (C (x, z) : Y)) ≤
        ENNReal.ofReal ((1 / (2 * τ)) * delta2Psi τ α z z * α (x, 0)) := by
  have hτ : 0 < τ := hΔ.pos
  refine stability_delta2_dyadic hComp hΔ 2 (fun m p ↦ (p.1, ((2⁻¹ : ℝ) ^ m) • p.2))
    (fun p ↦ by simp) (fun j p ↦ by simp [pow_succ', mul_smul])
    (fun a b q ↦ by simp [pow_add, mul_smul, add_comm a b])
    hφ0z hφx0 (fun n z ↦ rfl) (fun n x ↦ by simp)
    (p0 := (τ ^ 2)⁻¹) (c := τ ^ 3 / 2) (by positivity) (by positivity)
    (f_step := fun q ↦ α ((2⁻¹ : ℝ) • q.2, (2⁻¹ : ℝ) • q.2))
    (a_side := fun q ↦ α (q.1, 0))
    (bnd := fun q ↦ (1 / (2 * τ)) * delta2Psi τ α q.2 q.2 * α (q.1, 0))
    (c_lim := fun q ↦ (1 / 2) * α (q.1, 0))
    (fun _ ↦ hα_nonneg _) (fun _ ↦ hα_nonneg _)
    (fun q ↦ mul_nonneg (mul_nonneg (by positivity)
      (delta2Psi_nonneg hτ.le hα_nonneg _ _)) (hα_nonneg _))
    (fun _ _ ↦ rfl) (fun q ↦ by simpa only [← mul_smul, ← pow_succ'] using hα_sum q.2 q.2)
    (fun ⟨a, b⟩ ↦ by
      have h := hφ_bound a 0 ((2⁻¹ : ℝ) • b) ((2⁻¹ : ℝ) • b)
      rw [show ((addQuadDiff φ a 0 ((2⁻¹ : ℝ) • b) ((2⁻¹ : ℝ) • b) : ρ.space) : Y) =
          (φ (a, b) : Y) - ((2 : ℝ) ^ 2) • (φ (a, ((2⁻¹ : ℝ) ^ 1) • b) : Y) by
        simp only [addQuadDiff_def, add_zero, sub_zero,
          show (2⁻¹ : ℝ) • b + (2⁻¹ : ℝ) • b = b by rw [← add_smul]; norm_num, sub_self,
          hφx0, pow_one, Submodule.coe_sub, Submodule.coe_smul_of_tower]; module, mul_comm] at h
      exact h)
    (fun j ↦ dyadic_coeff_eq hτ.ne' 2 j)
    (fun ⟨x, z⟩ ↦ by
      have heq : 2 * ((1 / (2 * τ)) * delta2Psi τ α z z * α (x, 0)) / τ =
          (τ ^ 2)⁻¹ * delta2Psi τ α z z * α (x, 0) := by field_simp [hτ.ne']
      rw [delta2Psi_def] at heq ⊢; simpa only [← mul_smul, ← pow_succ'] using heq.ge)
    (fun ⟨x, z⟩ m j ↦ by
      have hpow := tau_pow_mul_ratio_pow τ (τ ^ 3 / 2) 2 m j (by field_simp [hτ.ne'])
      simp only [smul_smul, ← pow_add, add_comm]; rw [← mul_assoc, hpow, mul_assoc])
    (fun ⟨x, z⟩ n ↦ by
      rw [delta2Psi_def, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_right,
        ← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun j ↦ ?_
      have hpow := tau_pow_mul_ratio_pow τ (τ ^ 3 / 2) 2 n j (by field_simp [hτ.ne'])
      rw [smul_half_pow_comp, smul_smul, ← pow_succ', ← mul_assoc (τ ^ (2 * n + 1)),
        ← mul_assoc (τ ^ (2 * n + 1)),
        show τ ^ (2 * n + 1) * (1 / (2 * τ)) = (1 / 2) * τ ^ (2 * n) by
          rw [pow_succ]; field_simp [hτ.ne'],
        mul_assoc (1 / 2), ← mul_assoc (τ ^ (2 * n)), hpow]; ring)
    (fun _ hM n ⟨x, z⟩ ↦ by
      have h := congrArg (fun u : ρ.space ↦ ((4 : ℝ) ^ n) • (u : Y))
        (hM.map_pow_two_inv_smul_right n x z)
      simp only [Submodule.coe_smul_of_tower, smul_smul, ← mul_pow] at h
      rw [mul_inv_cancel₀ (by norm_num : (4 : ℝ) ≠ 0), one_pow, one_smul] at h
      rw [show (2 : ℝ) ^ (2 * n) = (4 : ℝ) ^ n by rw [pow_mul]; norm_num]; exact h.symm)
    fun x y z w ↦ ?_
  have hdiff_le : ∀ n : ℕ,
      ρ ((addQuadDiff (fun q ↦ ((2 : ℝ) ^ (2 * n)) • φ (q.1, ((2⁻¹ : ℝ) ^ n) • q.2))
        x y z w : ρ.space) : Y) ≤
      ENNReal.ofReal (τ ^ (2 * n) * α (x, y) *
        α (((2⁻¹ : ℝ) ^ n) • z, ((2⁻¹ : ℝ) ^ n) • w)) := fun n ↦ by
    rw [addQuadDiff_smul_right_eq, mul_assoc]
    exact rho_pow_two_smul_ofReal_le hΔ (2 * n) (addQuadDiff φ _ _ _ _).2 (hφ_bound _ _ _ _)
  have h0 : Filter.Tendsto (fun n : ℕ ↦ τ ^ (2 * n) * α (x, y) *
      α (((2⁻¹ : ℝ) ^ n) • z, ((2⁻¹ : ℝ) ^ n) • w)) Filter.atTop (nhds 0) := by
    convert (tendsto_const_nhds (x := α (x, y))).mul (hα_lim z w) using 1
    · ext n; ring
    · simp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (ofReal_tendsto_zero_of_tendsto_zero h0) (fun _ ↦ bot_le) hdiff_le

/-- Stability of the additive-quadratic functional equation in a $\rho$-complete convex modular
space satisfying the $\Delta_2$-condition (`Theorem 3.1`). -/
theorem stability_delta2 {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] {ρ : FunctionModular ℝ Y} [ρ.IsConvex]
    (hComp : ρ.IsCompleteSpace) {τ : ℝ} (hΔ : ρ.HasDelta2 τ)
    {α : X × X → ℝ} (hα_nonneg : ∀ p : X × X, 0 ≤ α p)
    (hα_sum1 : ∀ x y : X,
      Summable (fun j : ℕ ↦
        (τ ^ 2 / 2) ^ (j + 1) * α (((2⁻¹ : ℝ) ^ (j + 1)) • x, ((2⁻¹ : ℝ) ^ (j + 1)) • y)))
    (hα_lim1 : ∀ x y : X,
      Filter.Tendsto
        (fun n : ℕ ↦ τ ^ n * α (((2⁻¹ : ℝ) ^ n) • x, ((2⁻¹ : ℝ) ^ n) • y))
        Filter.atTop (nhds 0))
    (hα_sum2 : ∀ x y : X,
      Summable (fun j : ℕ ↦
        (τ ^ 3 / 2) ^ (j + 1) * α (((2⁻¹ : ℝ) ^ (j + 1)) • x, ((2⁻¹ : ℝ) ^ (j + 1)) • y)))
    (hα_lim2 : ∀ x y : X,
      Filter.Tendsto
        (fun n : ℕ ↦ τ ^ (2 * n) * α (((2⁻¹ : ℝ) ^ n) • x, ((2⁻¹ : ℝ) ^ n) • y))
        Filter.atTop (nhds 0))
    {φ : X × X → ρ.space} (hφ0z : ∀ z : X, φ (0, z) = 0) (hφx0 : ∀ x : X, φ (x, 0) = 0)
    (hφ_bound : ∀ x y z w : X,
      ρ ((addQuadDiff φ x y z w : ρ.space) : Y) ≤ ENNReal.ofReal (α (x, y) * α (z, w))) :
    ∃! H : X × X → ρ.space, IsAdditiveQuadratic H ∧
      ∀ x z : X, ρ ((φ (x, z) : Y) - (H (x, z) : Y)) ≤
        ENNReal.ofReal (min ((1 / 2) * delta2Phi τ α x x * α (z, 0))
          ((1 / (2 * τ)) * delta2Psi τ α z z * α (x, 0))) := by
  by_cases hsub : Subsingleton ρ.space
  · exact @subsingleton_existsUnique X Y _ _ _ ρ hsub φ _
  have : Nontrivial ρ.space := not_subsingleton_iff_nontrivial.1 hsub
  have hτ2 : 2 ≤ τ := ρ.hasDelta2_two_le_of_nontrivial hΔ
  obtain ⟨A, ⟨hA_aq, hA_bound⟩, hA_uniq⟩ :=
    stability_delta2_left hComp hΔ hα_nonneg hα_sum1 hα_lim1 hφ0z hφx0 hφ_bound
  obtain ⟨C, ⟨hC_aq, hC_bound⟩, _⟩ :=
    stability_delta2_right hComp hΔ hα_nonneg hα_sum2 hα_lim2 hφ0z hφx0 hφ_bound
  have hAC : A = C := by
    ext ⟨x, z⟩
    have hhalf_le : ∀ n : ℕ, ρ ((1 / 2 : ℝ) • ((A (x, z) : Y) - (C (x, z) : Y))) ≤
        ENNReal.ofReal ((1 / 4) * α (z, 0) * ((2 / τ) ^ n *
          ∑' j : ℕ, (τ ^ 2 / 2) ^ (n + j + 1) *
            α (((2⁻¹ : ℝ) ^ (n + j + 1)) • x, ((2⁻¹ : ℝ) ^ (n + j + 1)) • x)) +
          (1 / (4 * τ)) * delta2Psi τ α z z * (τ ^ n * α (((2⁻¹ : ℝ) ^ n) • x, 0))) := fun n ↦ by
      rw [show (1 / 2 : ℝ) • ((A (x, z) : Y) - (C (x, z) : Y)) =
        (1 / 2 : ℝ) • (((2 : ℝ) ^ n) •
          ((A (((2⁻¹ : ℝ) ^ n) • x, z) : Y) - (φ (((2⁻¹ : ℝ) ^ n) • x, z) : Y))) +
        (1 / 2 : ℝ) • (((2 : ℝ) ^ n) •
          ((φ (((2⁻¹ : ℝ) ^ n) • x, z) : Y) - (C (((2⁻¹ : ℝ) ^ n) • x, z) : Y))) by
          rw [scale_left_of_isAdditiveQuadratic hA_aq,
            scale_left_of_isAdditiveQuadratic hC_aq]; module]
      refine (rho_half_add_half_ofReal_le ρ
        (rho_pow_two_smul_ofReal_le hΔ n (ρ.space.sub_mem (A _).2 (φ _).2)
          (by rw [ρ.map_sub_rev]; exact hA_bound (((2⁻¹ : ℝ) ^ n) • x) z))
        (rho_pow_two_smul_ofReal_le hΔ n (ρ.space.sub_mem (φ _).2 (C _).2)
          (hC_bound (((2⁻¹ : ℝ) ^ n) • x) z))
        (mul_nonneg (by positivity)
          (mul_nonneg (mul_nonneg (by norm_num) (delta2Phi_nonneg hα_nonneg _ _)) (hα_nonneg _)))
        (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity)
          (delta2Psi_nonneg hΔ.pos.le hα_nonneg _ _)) (hα_nonneg _)))).trans_eq
        (congrArg ENNReal.ofReal ?_)
      rw [← mul_assoc (τ ^ n), mul_left_comm (τ ^ n) (1 / 2), ← mul_assoc (τ ^ n),
        show τ ^ n * delta2Phi τ α (((2⁻¹ : ℝ) ^ n) • x) (((2⁻¹ : ℝ) ^ n) • x) =
          (2 / τ) ^ n * ∑' j : ℕ, (τ ^ 2 / 2) ^ (n + j + 1) *
            α (((2⁻¹ : ℝ) ^ (n + j + 1)) • x, ((2⁻¹ : ℝ) ^ (n + j + 1)) • x) by
          rw [delta2Phi_def, ← tsum_mul_left, ← tsum_mul_left]; congr 1; ext j
          have hpow := tau_pow_mul_ratio_pow τ (τ ^ 2 / 2) 1 n j
            (by rw [pow_one]; field_simp [hΔ.pos.ne'])
          simp only [one_mul] at hpow; rw [smul_half_pow_comp, ← mul_assoc, hpow, mul_assoc]];
        ring
    have hlim_rhs : Filter.Tendsto (fun n : ℕ ↦
        ENNReal.ofReal ((1 / 4) * α (z, 0) * ((2 / τ) ^ n *
          ∑' j : ℕ, (τ ^ 2 / 2) ^ (n + j + 1) *
            α (((2⁻¹ : ℝ) ^ (n + j + 1)) • x, ((2⁻¹ : ℝ) ^ (n + j + 1)) • x)) +
          (1 / (4 * τ)) * delta2Psi τ α z z * (τ ^ n * α (((2⁻¹ : ℝ) ^ n) • x, 0))))
        Filter.atTop (nhds 0) :=
      ofReal_tendsto_zero_of_tendsto_zero <| by
        simpa [mul_zero, add_zero] using ((tendsto_const_nhds (x := (1 / 4) * α (z, 0))).mul
          (pow_mul_tsum_nat_add_tendsto_zero (by positivity) ((div_le_one hΔ.pos).2 hτ2)
            (fun j ↦ mul_nonneg (by positivity) (hα_nonneg _)) (hα_sum1 x x))).add
          ((tendsto_const_nhds (x := (1 / (4 * τ)) * delta2Psi τ α z z)).mul (hα_lim1 x 0))
    exact sub_eq_zero.1 ((smul_eq_zero.1 ((ρ.map_eq_zero_iff _).1
      (nonpos_iff_eq_zero.1 (ge_of_tendsto' hlim_rhs hhalf_le)))).resolve_left (by norm_num))
  exact ⟨A, ⟨hA_aq, fun x z ↦ by
      rw [ENNReal.ofReal_min]; exact le_min (hA_bound x z) (hAC ▸ hC_bound x z)⟩,
    fun H' ⟨hH'_aq, hH'_bound⟩ ↦ hA_uniq H' ⟨hH'_aq, fun x z ↦
      (hH'_bound x z).trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))⟩⟩

/-- Power-type stability corollary (`Corollary 3.2`) for `r > Real.logb 2 (τ ^ 2 / 2)` and
`θ > 0` in a $\rho$-complete convex modular space satisfying the $\Delta_2$-condition. -/
theorem stability_delta2_rpow {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [AddCommGroup Y] [Module ℝ Y] {ρ : FunctionModular ℝ Y} [ρ.IsConvex]
    (hComp : ρ.IsCompleteSpace) {τ : ℝ} (hΔ : ρ.HasDelta2 τ)
    {r θ : ℝ} (hr : Real.logb 2 (τ ^ 2 / 2) < r) (hθ : 0 < θ)
    {φ : X × X → ρ.space} (hφ0z : ∀ z : X, φ (0, z) = 0) (hφx0 : ∀ x : X, φ (x, 0) = 0)
    (hφ_bound : ∀ x y z w : X,
      ρ ((addQuadDiff φ x y z w : ρ.space) : Y) ≤
        ENNReal.ofReal (θ * (‖x‖ ^ r + ‖y‖ ^ r) * (‖z‖ ^ r + ‖w‖ ^ r))) :
    ∃! H : X × X → ρ.space, IsAdditiveQuadratic H ∧
      ∀ x z : X, ρ ((φ (x, z) : Y) - (H (x, z) : Y)) ≤
        ENNReal.ofReal (θ * τ ^ 2 * ‖x‖ ^ r * ‖z‖ ^ r / (2 ^ (r + 1) - τ ^ 2)) := by
  by_cases hsub : Subsingleton ρ.space
  · exact @subsingleton_existsUnique X Y _ _ _ ρ hsub φ _
  have : Nontrivial ρ.space := not_subsingleton_iff_nontrivial.1 hsub
  have hτ2 : 2 ≤ τ := ρ.hasDelta2_two_le_of_nontrivial hΔ; have hτ : 0 < τ := by linarith
  have hrpow_gt : τ ^ 2 / 2 < (2 : ℝ) ^ r :=
    (Real.logb_lt_iff_lt_rpow one_lt_two (by positivity)).1 hr
  have hr_pos : 0 < r := by
    linarith [(Real.le_logb_iff_rpow_le one_lt_two (by positivity)).2
      (by rw [Real.rpow_one]; nlinarith : (2 : ℝ) ^ (1 : ℝ) ≤ τ ^ 2 / 2)]
  have hdenom_pos : 0 < (2 : ℝ) ^ (r + 1) - τ ^ 2 := by
    rw [Real.rpow_add_one two_ne_zero r]; linarith
  have hr2_pos : 0 < (2 : ℝ) ^ r := Real.rpow_pos_of_pos zero_lt_two r
  have hinv : (2⁻¹ : ℝ) ^ r = ((2 : ℝ) ^ r)⁻¹ := Real.inv_rpow zero_le_two r
  let q : ℝ := (τ ^ 2 / 2) * (2⁻¹ : ℝ) ^ r
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    dsimp only [q]; rw [hinv, ← div_eq_mul_inv]; exact (div_lt_one hr2_pos).2 hrpow_gt
  let α : X × X → ℝ := fun p ↦ Real.sqrt θ * (‖p.1‖ ^ r + ‖p.2‖ ^ r)
  have hα_nonneg : ∀ p : X × X, 0 ≤ α p := fun p ↦ mul_nonneg (Real.sqrt_nonneg θ)
    (add_nonneg (Real.rpow_nonneg (norm_nonneg _) r) (Real.rpow_nonneg (norm_nonneg _) r))
  have hα_scale : ∀ (k : ℕ) (x y : X),
      α (((2⁻¹ : ℝ) ^ k) • x, ((2⁻¹ : ℝ) ^ k) • y) = ((2⁻¹ : ℝ) ^ r) ^ k * α (x, y) := by
    have hnorm (k : ℕ) (u : X) : ‖((2⁻¹ : ℝ) ^ k) • u‖ ^ r = ((2⁻¹ : ℝ) ^ r) ^ k * ‖u‖ ^ r := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity),
        Real.mul_rpow (by positivity) (norm_nonneg u), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity), mul_comm (k : ℝ) r,
        Real.rpow_mul (by positivity), Real.rpow_natCast]
    intro k x y; dsimp only [α]; rw [hnorm k x, hnorm k y]; ring
  have hterm : ∀ (x y : X) (j : ℕ),
      (τ ^ 2 / 2) ^ (j + 1) * α (((2⁻¹ : ℝ) ^ (j + 1)) • x, ((2⁻¹ : ℝ) ^ (j + 1)) • y) =
        (q * α (x, y)) * q ^ j := fun x y j ↦ by
    rw [hα_scale (j + 1) x y]; dsimp only [q]; rw [mul_pow, pow_succ']; ring
  have hα_sum : ∀ x y : X, Summable (fun j : ℕ ↦
      (τ ^ 2 / 2) ^ (j + 1) * α (((2⁻¹ : ℝ) ^ (j + 1)) • x, ((2⁻¹ : ℝ) ^ (j + 1)) • y)) :=
    fun x y ↦ by simp_rw [hterm]; exact (summable_geometric_of_lt_one hq0 hq1).mul_left _
  have hα_lim : ∀ x y : X, Filter.Tendsto
      (fun n : ℕ ↦ τ ^ n * α (((2⁻¹ : ℝ) ^ n) • x, ((2⁻¹ : ℝ) ^ n) • y))
      Filter.atTop (nhds 0) := fun x y ↦ by
    rw [show (fun n : ℕ ↦ τ ^ n * α (((2⁻¹ : ℝ) ^ n) • x, ((2⁻¹ : ℝ) ^ n) • y)) =
        fun n : ℕ ↦ (τ * (2⁻¹ : ℝ) ^ r) ^ n * α (x, y) by
      ext n; rw [hα_scale n x y, mul_pow, mul_assoc]]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (by rw [hinv, ← div_eq_mul_inv]; exact (div_lt_one hr2_pos).2 (by nlinarith) :
        τ * (2⁻¹ : ℝ) ^ r < 1)).mul_const _
  simpa only [show ∀ x z : X, (1 / 2) * delta2Phi τ α x x * α (z, 0) =
      θ * τ ^ 2 * ‖x‖ ^ r * ‖z‖ ^ r / ((2 : ℝ) ^ (r + 1) - τ ^ 2) by
    intro x z
    rw [show delta2Phi τ α x x = (q / (1 - q)) * (Real.sqrt θ * (2 * ‖x‖ ^ r)) by
        rw [delta2Phi_def]; simp_rw [hterm]; rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
        dsimp only [α]; ring,
      show q / (1 - q) = τ ^ 2 / ((2 : ℝ) ^ (r + 1) - τ ^ 2) by
        dsimp only [q]; rw [hinv, Real.rpow_add_one two_ne_zero r]
        field_simp [hr2_pos.ne', hdenom_pos.ne'],
      show α (z, 0) = Real.sqrt θ * ‖z‖ ^ r by
        dsimp only [α]; rw [norm_zero, Real.zero_rpow hr_pos.ne', add_zero],
      show (1 / 2) * (τ ^ 2 / ((2 : ℝ) ^ (r + 1) - τ ^ 2) * (Real.sqrt θ * (2 * ‖x‖ ^ r))) *
        (Real.sqrt θ * ‖z‖ ^ r) =
        (Real.sqrt θ * Real.sqrt θ) * τ ^ 2 * ‖x‖ ^ r * ‖z‖ ^ r / ((2 : ℝ) ^ (r + 1) - τ ^ 2) by
        ring, Real.mul_self_sqrt hθ.le]] using
    stability_delta2_left hComp hΔ hα_nonneg hα_sum hα_lim hφ0z hφx0 fun x y z w ↦ by
      rw [show α (x, y) * α (z, w) = θ * (‖x‖ ^ r + ‖y‖ ^ r) * (‖z‖ ^ r + ‖w‖ ^ r) by
        dsimp only [α]; rw [mul_mul_mul_comm, Real.mul_self_sqrt hθ.le]; ring]
      exact hφ_bound x y z w

end Papers.arxiv_2406_15436
