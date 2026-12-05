module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szilárd Csaba László, "A proximal-gradient
   inertial algorithm with Tikhonov regularization: strong convergence to the minimal norm
   solution", arXiv:2407.10350, https://arxiv.org/abs/2407.10350. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10350.Defs
public import Papers.arxiv_2407_10350.DescentAndPillars
public import Papers.arxiv_2407_10350.TikhonovProperties
public import PaperLib.Analysis.SpecificLimits.StolzCesaro

/-!
# Strong Convergence and Fast Energy Rates for `(TIREPROG)`

Integrating factor sequence $\pi_k = \left(\prod_{i=k_0}^k (1 - \alpha_i)\right)^{-1}$,
telescoping Lyapunov energy bound (`\eqref{energy3}`), strong convergence and fast
objective/velocity/subgradient rates, and fast energy rates when
$t_k^2 \varepsilon_k$ does not diverge to $+\infty$.

## Main declarations

* `Papers.arxiv_2407_10350.piSeq`, `Papers.arxiv_2407_10350.piSeq_def`,
  `Papers.arxiv_2407_10350.piSeq_pos`, `Papers.arxiv_2407_10350.piSeq_strictMonoOn`,
  `Papers.arxiv_2407_10350.piSeq_mul_alphaSeq`,
  `Papers.arxiv_2407_10350.sum_piSeq_mul_alphaSeq`: integrating factor sequence and telescoping
  identities.
* `Papers.arxiv_2407_10350.energyFunctional_le_telescoping`: discrete Gronwall-type telescoping
  upper bound on the Lyapunov energy functional $E_{n+1}$.
* `Papers.arxiv_2407_10350.strong_convergence_and_rates`: strong convergence of $(x_k)$ and
  $(y_k)$ to the minimal-norm minimizer $x^*$, with $o(t_n^2 \varepsilon_n)$ energy decay,
  $o(\varepsilon_k)$ Tikhonov gap, $\mathcal{O}(\varepsilon_k)$ composite suboptimality, and
  $o(\sqrt{\varepsilon_k})$ discrete velocity, extrapolation gap, and subgradient residual rates.
* `Papers.arxiv_2407_10350.fast_energy_rates`: uniform energy boundedness and
  $\mathcal{O}(1 / t_{k-1}^2) + \mathcal{O}(\varepsilon_k)$ fast objective rates under either
  divergent $\pi_k \to +\infty$ with bounded ratio increments or bounded $\pi_k$ with summable
  Tikhonov increments.

## Source correspondence

* `\eqref{energy1}`, `\eqref{energy2}`, `\eqref{energy3}` (`proxgradtikhonovnew1.tex:444-463`):
  `piSeq`, `piSeq_pos`, `piSeq_strictMonoOn`, `piSeq_mul_alphaSeq`, `sum_piSeq_mul_alphaSeq`,
  `energyFunctional_le_telescoping`.
* , `\eqref{energyrate}` (`proxgradtikhonovnew1.tex:347-538`):
  `strong_convergence_and_rates`.
* , , `\eqref{interm}`
  (`proxgradtikhonovnew1.tex:541-596`): `fast_energy_rates`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2407_10350

/-! ### Integrating factor sequence `piSeq` and telescoping energy bound -/

section IntegratingFactor

/-- Integrating factor sequence $\pi_k = \left(\prod_{i=k_0}^k (1 - \alpha_i)\right)^{-1}$ used
to telescope the Lyapunov energy inequality. -/
def piSeq (t : ℕ → ℝ) (k₀ k : ℕ) : ℝ :=
  (∏ i ∈ Finset.Icc k₀ k, (1 - alphaSeq t i))⁻¹

/-- Definitional unfolding of `piSeq`. -/
theorem piSeq_def (t : ℕ → ℝ) (k₀ k : ℕ) :
    piSeq t k₀ k = (∏ i ∈ Finset.Icc k₀ k, (1 - alphaSeq t i))⁻¹ := by
  unfold piSeq
  rfl

private lemma icc_eq_insert_top {a b : ℕ} (hab : a ≤ b + 1) :
    Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
  ext x
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

private lemma prod_icc_succ_top (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b + 1) :
    ∏ i ∈ Finset.Icc a (b + 1), f i = (∏ i ∈ Finset.Icc a b, f i) * f (b + 1) := by
  have hnotmem : b + 1 ∉ Finset.Icc a b := by simp
  rw [icc_eq_insert_top hab, Finset.prod_insert hnotmem, mul_comm]

/-- Positivity of `piSeq t k₀ k` for `1 ≤ k₀ ≤ k` under condition `(T)`. -/
theorem piSeq_pos {t : ℕ → ℝ} (ht : IsConditionT t) {k₀ k : ℕ} (hk₀ : 1 ≤ k₀) (_hk : k₀ ≤ k) :
    0 < piSeq t k₀ k := by
  rw [piSeq_def, inv_pos]
  refine Finset.prod_pos fun i hi ↦ ?_
  have hi_ge : 1 ≤ i := hk₀.trans (Finset.mem_Icc.1 hi).1
  linarith [ht.alphaSeq_lt_one hi_ge]

private lemma piSeq_succ_mul_one_sub {t : ℕ → ℝ} (ht : IsConditionT t) {k₀ k : ℕ}
    (_hk₀ : 1 ≤ k₀) (hk : k₀ ≤ k + 1) :
    piSeq t k₀ (k + 1) * (1 - alphaSeq t (k + 1)) = piSeq t k₀ k := by
  have h1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
  have hne : 1 - alphaSeq t (k + 1) ≠ 0 := by linarith [ht.alphaSeq_lt_one h1]
  rw [piSeq_def, piSeq_def, prod_icc_succ_top _ hk, mul_inv, mul_assoc,
    inv_mul_cancel₀ hne, mul_one]

/-- Strict monotonicity of `piSeq t k₀` on `Set.Ici k₀` when `1 ≤ k₀` under condition `(T)`. -/
theorem piSeq_strictMonoOn {t : ℕ → ℝ} (ht : IsConditionT t) {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    StrictMonoOn (piSeq t k₀) (Set.Ici k₀) := by
  have hstep : ∀ k : ℕ, k₀ ≤ k → piSeq t k₀ k < piSeq t k₀ (k + 1) := fun k hk ↦ by
    have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
    have hpos : 0 < piSeq t k₀ (k + 1) := piSeq_pos ht hk₀ (Nat.le_succ_of_le hk)
    have hlt1 : 1 - alphaSeq t (k + 1) < 1 := by linarith [ht.alphaSeq_pos hk1]
    calc piSeq t k₀ k = piSeq t k₀ (k + 1) * (1 - alphaSeq t (k + 1)) :=
          (piSeq_succ_mul_one_sub ht hk₀ (Nat.le_succ_of_le hk)).symm
      _ < piSeq t k₀ (k + 1) * 1 := mul_lt_mul_of_pos_left hlt1 hpos
      _ = piSeq t k₀ (k + 1) := mul_one _
  intro a ha b _hb hab
  induction b with
  | zero => exact absurd hab (Nat.not_lt_zero a)
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hab with hlt | rfl
    · exact (ih (ha.trans hlt.le) hlt).trans (hstep m (ha.trans hlt.le))
    · exact hstep a ha

/-- Telescoping identity `piSeq t k₀ k * alphaSeq t k = piSeq t k₀ k - piSeq t k₀ (k - 1)` for
`1 ≤ k₀ < k` under condition `(T)`. -/
theorem piSeq_mul_alphaSeq {t : ℕ → ℝ} (ht : IsConditionT t) {k₀ k : ℕ}
    (hk₀ : 1 ≤ k₀) (hk : k₀ < k) :
    piSeq t k₀ k * alphaSeq t k = piSeq t k₀ k - piSeq t k₀ (k - 1) := by
  have hk1 : 1 ≤ k := hk₀.trans hk.le
  have hsub_add : (k - 1) + 1 = k := Nat.sub_add_cancel hk1
  have hrel : piSeq t k₀ k * (1 - alphaSeq t k) = piSeq t k₀ (k - 1) := by
    have h := piSeq_succ_mul_one_sub ht hk₀ (k := k - 1) (by omega)
    rwa [hsub_add] at h
  linarith

/-- Telescoping sum `∑ k ∈ Finset.Icc (k₀ + 1) n, piSeq t k₀ k * alphaSeq t k =
piSeq t k₀ n - piSeq t k₀ k₀` for `1 ≤ k₀` and `k₀ + 1 ≤ n`. -/
theorem sum_piSeq_mul_alphaSeq {t : ℕ → ℝ} (ht : IsConditionT t) {k₀ n : ℕ}
    (hk₀ : 1 ≤ k₀) (hn : k₀ + 1 ≤ n) :
    ∑ k ∈ Finset.Icc (k₀ + 1) n, piSeq t k₀ k * alphaSeq t k =
      piSeq t k₀ n - piSeq t k₀ k₀ := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton]
    have h := piSeq_mul_alphaSeq ht hk₀ (Nat.lt_succ_self k₀)
    have hsub : k₀ + 1 - 1 = k₀ := Nat.add_sub_cancel k₀ 1
    rwa [hsub] at h
  | succ m hm ih =>
    have hnotmem : m + 1 ∉ Finset.Icc (k₀ + 1) m := by simp
    rw [icc_eq_insert_top (Nat.le_succ_of_le hm), Finset.sum_insert hnotmem, ih,
      piSeq_mul_alphaSeq ht hk₀ (by omega), Nat.add_sub_cancel]
    ring

private lemma apply_x_ne_top_of_two_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → EReal} {g : H → ℝ} {gradG : H → H} {L s : ℝ} {t ε : ℕ → ℝ}
    {x y : ℕ → H} (hprob : IsCompositeConvexProblem f g gradG L)
    (hseq : IsTireprogSeq t gradG f s ε x y) (hs0 : 0 < s) {k : ℕ} (hk : 2 ≤ k) :
    f (x k) ≠ ⊤ := by
  have hsub : (k - 1) + 1 = k := Nat.sub_add_cancel (by omega)
  have hstep := (hseq (k - 1) (by omega)).2
  rw [hsub] at hstep
  rw [hstep, tireprogStepX_def]
  exact TauCeti.apply_proxGradStep_ne_top _ hprob.1 hprob.2.1 hprob.2.2.1
    (Real.toNNReal_pos.2 hs0) (y (k - 1))

private lemma tikhonovObj_sub_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → EReal} {g : H → ℝ} {gradG : H → H} {L : ℝ}
    (hprob : IsCompositeConvexProblem f g gradG L) {ε : ℕ → ℝ} {k : ℕ} (hε : 0 < ε k)
    {z : H} (hz : f z ≠ ⊤) :
    0 ≤ tikhonovObj g f ε k z - tikhonovObj g f ε k (tikhonovMinimizer g f ε k) := by
  have hmin := tikhonovMinimizer_le hprob hε hz
  rw [tikhonovObj_def, tikhonovObj_def]
  exact sub_nonneg.2 hmin

private lemma norm_tikhonovMinimizer_sq_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal} {g : H → ℝ} {gradG : H → H}
    {L : ℝ} (hprob : IsCompositeConvexProblem f g gradG L) {ε : ℕ → ℝ} {k : ℕ} (hε : 0 < ε k)
    {xStar : H} (hxStar : IsMinNormMinimizer g f xStar) :
    ‖tikhonovMinimizer g f ε k‖ ^ 2 ≤ ‖xStar‖ ^ 2 := by
  have hle := norm_tikhonovMinimizer_le_norm_minNormMinimizer hprob hε hxStar
  nlinarith [norm_nonneg (tikhonovMinimizer g f ε k), norm_nonneg xStar]

private lemma energyFunctional_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → EReal} {g : H → ℝ} {gradG : H → H} {L s : ℝ} {t ε : ℕ → ℝ}
    {x y : ℕ → H} (hprob : IsCompositeConvexProblem f g gradG L)
    (hseq : IsTireprogSeq t gradG f s ε x y) (hs0 : 0 < s) (hε_pos : ∀ k, 1 ≤ k → 0 < ε k)
    (xStar : H) {k : ℕ} (hk : 2 ≤ k) :
    0 ≤ energyFunctional g f t ε s x y (tikhonovMinimizer g f ε) xStar k := by
  rw [energyFunctional_def]
  have hdiff := tikhonovObj_sub_nonneg hprob (hε_pos k (by omega))
    (apply_x_ne_top_of_two_le hprob hseq hs0 hk)
  have h1 : 0 ≤ 2 * s * t (k - 1) ^ 2 *
      (tikhonovObj g f ε k (x k) - tikhonovObj g f ε k (tikhonovMinimizer g f ε k)) :=
    mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) hdiff
  linarith [sq_nonneg ‖etaSeq t x y k - xStar‖]

/-- **Telescoping Lyapunov energy upper bound (`\eqref{energy3}`, `L461`)**:
for `1 ≤ k₀` and `k₀ + 1 ≤ n`, integrating `\eqref{energy}` against `piSeq t k₀` bounds
`E (n + 1)` in terms of `‖xStar‖ ^ 2`, the weighted Tikhonov differences, and the initial energy
at `k₀ + 1`. -/
theorem energyFunctional_le_telescoping {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal} {g : H → ℝ} {gradG : H → H}
    {L s : ℝ} {t ε : ℕ → ℝ} {x y : ℕ → H}
    (hprob : IsCompositeConvexProblem f g gradG L) (ht : IsConditionT t)
    (hseq : IsTireprogSeq t gradG f s ε x y) (hs0 : 0 < s)
    (hε_pos : ∀ k, 1 ≤ k → 0 < ε k) (hε_anti : AntitoneOn ε (Set.Ici 1))
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (hsL : s ≤ 1 / (L + ε k₀))
    (xStar : H) (hxStar : IsMinNormMinimizer g f xStar) {n : ℕ} (hn : k₀ + 1 ≤ n) :
    energyFunctional g f t ε s x y (tikhonovMinimizer g f ε) xStar (n + 1) ≤
      ‖xStar‖ ^ 2 +
        (∑ k ∈ Finset.Icc (k₀ + 1) n,
          s * t k ^ 2 * (ε k - ε (k + 1)) * piSeq t k₀ k *
            ‖tikhonovMinimizer g f ε (k + 1)‖ ^ 2) / piSeq t k₀ n +
        (∑ k ∈ Finset.Icc (k₀ + 1) n,
          s * t k * ε k * piSeq t k₀ k *
            (‖xStar‖ ^ 2 - ‖tikhonovMinimizer g f ε (k + 1)‖ ^ 2)) / piSeq t k₀ n +
        (piSeq t k₀ k₀ *
            energyFunctional g f t ε s x y (tikhonovMinimizer g f ε) xStar (k₀ + 1) -
          piSeq t k₀ k₀ * ‖xStar‖ ^ 2) / piSeq t k₀ n := by
  set xBar := tikhonovMinimizer g f ε
  set E := energyFunctional g f t ε s x y xBar xStar
  have hstep_pi : ∀ k : ℕ, k₀ + 1 ≤ k →
      piSeq t k₀ k * E (k + 1) - piSeq t k₀ (k - 1) * E k ≤
        piSeq t k₀ k * alphaSeq t k * ‖xStar‖ ^ 2 +
          s * t k ^ 2 * (ε k - ε (k + 1)) * piSeq t k₀ k * ‖xBar (k + 1)‖ ^ 2 +
          s * t k * ε k * piSeq t k₀ k * (‖xStar‖ ^ 2 - ‖xBar (k + 1)‖ ^ 2) := by
    intro k hk
    have hk_ge : k₀ ≤ k := by omega
    have hk1 : 1 ≤ k := hk₀.trans hk_ge
    have hLk : 0 < L + ε k := add_pos_of_nonneg_of_pos hprob.2.2.2.2.1.nonneg (hε_pos k hk1)
    have hsLk : s ≤ 1 / (L + ε k) :=
      hsL.trans (one_div_le_one_div_of_le hLk
        (by linarith [hε_anti (Set.mem_Ici.2 hk₀) (Set.mem_Ici.2 hk1) hk_ge]))
    have hxk_dom : f (x k) ≠ ⊤ := apply_x_ne_top_of_two_le hprob hseq hs0 (k := k) (by omega)
    have hE1 := energyFunctional_succ_sub_le hprob.1 hprob.2.1 hprob.2.2.1 hLk
      hprob.2.2.2.1 hprob.2.2.2.2.1 ht hseq hk1 hs0 hsLk (hε_pos (k + 1) (by omega)).le
      (hε_anti (Set.mem_Ici.2 hk1) (Set.mem_Ici.2 (by omega : 1 ≤ k + 1)) (Nat.le_succ k))
      hxStar.1 hxk_dom
      (fun m hm ↦ tikhonovMinimizer_mem_dom hprob (k := m) (hε_pos m hm))
      (fun m hm ↦ tikhonovMinimizer_isMinOn hprob (k := m) (hε_pos m hm))
    have hpi_pos := piSeq_pos ht hk₀ hk_ge
    have hmul := mul_le_mul_of_nonneg_left hE1 hpi_pos.le
    have hlhs_id : piSeq t k₀ k * (E (k + 1) - E k + alphaSeq t k * E k) =
        piSeq t k₀ k * E (k + 1) - piSeq t k₀ (k - 1) * E k := by
      have hpa := piSeq_mul_alphaSeq ht hk₀ (by omega : k₀ < k)
      calc piSeq t k₀ k * (E (k + 1) - E k + alphaSeq t k * E k)
          = piSeq t k₀ k * E (k + 1) - (piSeq t k₀ k - piSeq t k₀ k * alphaSeq t k) * E k := by
            ring
        _ = piSeq t k₀ k * E (k + 1) - piSeq t k₀ (k - 1) * E k := by rw [hpa]; ring
    rw [hlhs_id] at hmul
    linarith [show piSeq t k₀ k * (alphaSeq t k * ‖xStar‖ ^ 2 +
        s * t k ^ 2 * (ε k - ε (k + 1)) * ‖xBar (k + 1)‖ ^ 2 +
        s * t k * ε k * (‖xStar‖ ^ 2 - ‖xBar (k + 1)‖ ^ 2)) =
      piSeq t k₀ k * alphaSeq t k * ‖xStar‖ ^ 2 +
        s * t k ^ 2 * (ε k - ε (k + 1)) * piSeq t k₀ k * ‖xBar (k + 1)‖ ^ 2 +
        s * t k * ε k * piSeq t k₀ k * (‖xStar‖ ^ 2 - ‖xBar (k + 1)‖ ^ 2) by ring]
  have htel : piSeq t k₀ n * E (n + 1) - piSeq t k₀ k₀ * E (k₀ + 1) ≤
      (∑ k ∈ Finset.Icc (k₀ + 1) n, piSeq t k₀ k * alphaSeq t k) * ‖xStar‖ ^ 2 +
        (∑ k ∈ Finset.Icc (k₀ + 1) n,
          s * t k ^ 2 * (ε k - ε (k + 1)) * piSeq t k₀ k * ‖xBar (k + 1)‖ ^ 2) +
        (∑ k ∈ Finset.Icc (k₀ + 1) n,
          s * t k * ε k * piSeq t k₀ k * (‖xStar‖ ^ 2 - ‖xBar (k + 1)‖ ^ 2)) := by
    induction n, hn using Nat.le_induction with
    | base =>
      simp only [Finset.Icc_self, Finset.sum_singleton]
      have h := hstep_pi (k₀ + 1) le_rfl
      have hsub : k₀ + 1 - 1 = k₀ := Nat.add_sub_cancel k₀ 1
      rw [hsub] at h
      exact h
    | succ m hm ih =>
      have hnotmem : m + 1 ∉ Finset.Icc (k₀ + 1) m := by simp
      rw [icc_eq_insert_top (Nat.le_succ_of_le hm), Finset.sum_insert hnotmem,
        Finset.sum_insert hnotmem, Finset.sum_insert hnotmem]
      have h1 := hstep_pi (m + 1) (Nat.le_succ_of_le hm)
      rw [Nat.add_sub_cancel] at h1
      linarith
  rw [sum_piSeq_mul_alphaSeq ht hk₀ hn] at htel
  have hpin_pos : 0 < piSeq t k₀ n := piSeq_pos ht hk₀ (by omega)
  have hpin_ne : piSeq t k₀ n ≠ 0 := hpin_pos.ne'
  have hmul_div :
      (‖xStar‖ ^ 2 +
        (∑ k ∈ Finset.Icc (k₀ + 1) n,
          s * t k ^ 2 * (ε k - ε (k + 1)) * piSeq t k₀ k * ‖xBar (k + 1)‖ ^ 2) / piSeq t k₀ n +
        (∑ k ∈ Finset.Icc (k₀ + 1) n,
          s * t k * ε k * piSeq t k₀ k * (‖xStar‖ ^ 2 - ‖xBar (k + 1)‖ ^ 2)) / piSeq t k₀ n +
        (piSeq t k₀ k₀ * E (k₀ + 1) - piSeq t k₀ k₀ * ‖xStar‖ ^ 2) / piSeq t k₀ n) *
        piSeq t k₀ n =
      piSeq t k₀ n * ‖xStar‖ ^ 2 +
        (∑ k ∈ Finset.Icc (k₀ + 1) n,
          s * t k ^ 2 * (ε k - ε (k + 1)) * piSeq t k₀ k * ‖xBar (k + 1)‖ ^ 2) +
        (∑ k ∈ Finset.Icc (k₀ + 1) n,
          s * t k * ε k * piSeq t k₀ k * (‖xStar‖ ^ 2 - ‖xBar (k + 1)‖ ^ 2)) +
        (piSeq t k₀ k₀ * E (k₀ + 1) - piSeq t k₀ k₀ * ‖xStar‖ ^ 2) := by
    field_simp
  refine (mul_le_mul_iff_of_pos_right hpin_pos).1 ?_
  rw [hmul_div]
  linarith [show E (n + 1) * piSeq t k₀ n = piSeq t k₀ n * E (n + 1) by ring]

end IntegratingFactor

/-! ### Strong convergence and convergence rates -/

section StrongConvergence

private lemma tendsto_atTop_of_tendsto_sq_mul_eps_atTop {t ε : ℕ → ℝ} (ht : IsConditionT t)
    (hε_pos : ∀ k, 1 ≤ k → 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0))
    (htop_t2e : Tendsto (fun k ↦ t k ^ 2 * ε k) atTop atTop) :
    Tendsto t atTop atTop := by
  rw [tendsto_atTop]
  intro B
  set B' : ℝ := max B 1
  have hB'_pos : 0 < B' := by positivity
  have hB_le : B ≤ B' := le_max_left B 1
  have hlim1 : Tendsto (fun k ↦ B' ^ 2 * ε k) atTop (𝓝 0) := by
    simpa using hε_lim.const_mul (B' ^ 2)
  filter_upwards [eventually_ge_atTop 1, hlim1.eventually (gt_mem_nhds zero_lt_one),
    htop_t2e.eventually_gt_atTop 1] with k hk1_ge hk1 hk2
  have hlt_sq : B' ^ 2 * ε k < t k ^ 2 * ε k := hk1.trans hk2
  have hsq : B' ^ 2 < t k ^ 2 := lt_of_mul_lt_mul_right hlt_sq (hε_pos k hk1_ge).le
  have ht_pos : 0 < t k := ht.pos k
  nlinarith

private lemma etaSeq_sub_eq_velocity_add {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {t : ℕ → ℝ} {gradG : H → H} {f : H → EReal} {s : ℝ} {ε : ℕ → ℝ} {x y : ℕ → H}
    (ht : IsConditionT t) (hseq : IsTireprogSeq t gradG f s ε x y) (xStar : H)
    {k : ℕ} (hk : 1 ≤ k) :
    etaSeq t x y k - xStar = (t (k - 1) - 1) • (x k - x (k - 1)) + (x k - xStar) := by
  have ht_prev : t (k - 1) ≠ 0 := ht.ne_zero (k - 1)
  have ht_curr : t k ≠ 0 := ht.ne_zero k
  have ht_sub : t k - 1 ≠ 0 := sub_ne_zero.2 (ht.one_lt hk).ne'
  rw [etaSeq_def, (hseq k hk).1, tireprogStepY_def]
  simp only [smul_add, smul_sub, smul_smul]
  have hc1 : t (k - 1) ^ 2 / (t k - 1) +
      t (k - 1) ^ 2 / (t k - 1) * ((t k - 1) * (t (k - 1) - 1) / t (k - 1) ^ 2) -
      t (k - 1) ^ 2 / (t k - 1) * ((-t k ^ 2 + t k + t (k - 1) ^ 2) /
        (t (k - 1) ^ 2 * t k)) -
      t (k - 1) ^ 2 / t k = t (k - 1) := by
    field_simp
    ring
  have hc2 : t (k - 1) ^ 2 / (t k - 1) * ((t k - 1) * (t (k - 1) - 1) / t (k - 1) ^ 2) =
      t (k - 1) - 1 := by
    field_simp
  calc (t (k - 1) ^ 2 / (t k - 1)) • x k +
        ((t (k - 1) ^ 2 / (t k - 1) * ((t k - 1) * (t (k - 1) - 1) / t (k - 1) ^ 2)) • x k -
          (t (k - 1) ^ 2 / (t k - 1) * ((t k - 1) * (t (k - 1) - 1) / t (k - 1) ^ 2)) •
            x (k - 1)) -
        (t (k - 1) ^ 2 / (t k - 1) * ((-t k ^ 2 + t k + t (k - 1) ^ 2) /
          (t (k - 1) ^ 2 * t k))) • x k -
        (t (k - 1) ^ 2 / t k) • x k - xStar
      = (t (k - 1) ^ 2 / (t k - 1) +
          t (k - 1) ^ 2 / (t k - 1) * ((t k - 1) * (t (k - 1) - 1) / t (k - 1) ^ 2) -
          t (k - 1) ^ 2 / (t k - 1) * ((-t k ^ 2 + t k + t (k - 1) ^ 2) /
            (t (k - 1) ^ 2 * t k)) -
          t (k - 1) ^ 2 / t k) • x k -
        (t (k - 1) ^ 2 / (t k - 1) * ((t k - 1) * (t (k - 1) - 1) / t (k - 1) ^ 2)) •
          x (k - 1) - xStar := by module
    _ = t (k - 1) • x k - (t (k - 1) - 1) • x (k - 1) - xStar := by rw [hc1, hc2]
    _ = (t (k - 1) - 1) • x k - (t (k - 1) - 1) • x (k - 1) + (x k - xStar) := by
          simp only [sub_smul, one_smul]
          abel

private lemma tendsto_div_sqrt_eps_succ_of_prev {u : ℕ → ℝ} {ε : ℕ → ℝ}
    (hu_nn : ∀ n, 0 ≤ u n) (hε_pos : ∀ k, 1 ≤ k → 0 < ε k)
    (heps_ev : ∀ᶠ n in atTop, ε n / ε (n + 1) ≤ 2)
    (hu_prev : Tendsto (fun n ↦ u n / Real.sqrt (ε n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ u n / Real.sqrt (ε (n + 1))) atTop (𝓝 0) := by
  have hlim2 : Tendsto (fun n ↦ 2 * (u n / Real.sqrt (ε n))) atTop (𝓝 0) := by
    simpa using hu_prev.const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim2
    (Eventually.of_forall fun n ↦ div_nonneg (hu_nn n) (Real.sqrt_nonneg _)) ?_
  filter_upwards [eventually_ge_atTop 1, heps_ev] with n hn1 hr
  have hε0_pos := hε_pos n hn1
  have hε1_pos := hε_pos (n + 1) (by omega)
  have hrt_le : Real.sqrt (ε n) ≤ 2 * Real.sqrt (ε (n + 1)) := by
    have hle : ε n ≤ 4 * ε (n + 1) := by linarith [(div_le_iff₀ hε1_pos).1 hr]
    calc Real.sqrt (ε n) ≤ Real.sqrt (4 * ε (n + 1)) := Real.sqrt_le_sqrt hle
      _ = 2 * Real.sqrt (ε (n + 1)) := by
          have h4 : Real.sqrt 4 = 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [Real.sqrt_mul (by norm_num), h4]
  calc u n / Real.sqrt (ε (n + 1))
      = (u n / Real.sqrt (ε n)) * (Real.sqrt (ε n) / Real.sqrt (ε (n + 1))) := by
        have : Real.sqrt (ε n) ≠ 0 := (Real.sqrt_pos.2 hε0_pos).ne'
        field_simp
    _ ≤ (u n / Real.sqrt (ε n)) * 2 := by
        gcongr
        · exact div_nonneg (hu_nn n) (Real.sqrt_nonneg _)
        · exact (div_le_iff₀ (Real.sqrt_pos.2 hε1_pos)).2 hrt_le
    _ = 2 * (u n / Real.sqrt (ε n)) := by ring

private lemma energyFunctional_div_tendsto_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal} {g : H → ℝ} {gradG : H → H}
    {L s : ℝ} {t ε : ℕ → ℝ} {x y : ℕ → H}
    (hprob : IsCompositeConvexProblem f g gradG L) (ht : IsConditionT t)
    (hseq : IsTireprogSeq t gradG f s ε x y) (hs0 : 0 < s)
    (hε_pos : ∀ k, 1 ≤ k → 0 < ε k) (hε_anti : AntitoneOn ε (Set.Ici 1))
    (hε_lim : Tendsto ε atTop (𝓝 0))
    {k₀ : ℕ} (hk₀ : 2 ≤ k₀) (hsL : s ≤ 1 / (L + ε k₀))
    (hliminf : 0 < Filter.liminf (fun k ↦ (-t k ^ 2 + t k + t (k - 1) ^ 2) / t k) atTop)
    (hmono_t2e : ∀ k, k₀ + 1 ≤ k → t (k - 1) ^ 2 * ε (k - 1) ≤ t k ^ 2 * ε k)
    (htop_t2e : Tendsto (fun k ↦ t k ^ 2 * ε k) atTop atTop)
    (hdiff_eps : Tendsto (fun k ↦ t k * (ε k - ε (k + 1)) / ε k) atTop (𝓝 0)) :
    Tendsto (fun n ↦ energyFunctional g f t ε s x y
      (tikhonovMinimizer g f ε) (minNormMinimizer g f) (n + 1) / (t n ^ 2 * ε n))
      atTop (𝓝 0) := by
  have hk₀1 : 1 ≤ k₀ := by omega
  set xStar := minNormMinimizer g f
  have hxStar : IsMinNormMinimizer g f xStar := minNormMinimizer_spec hprob
  set xBar := tikhonovMinimizer g f ε
  set E := energyFunctional g f t ε s x y xBar xStar
  set c₀ : ℝ := Filter.liminf (fun k ↦ (-t k ^ 2 + t k + t (k - 1) ^ 2) / t k) atTop
  have hc₀_pos : 0 < c₀ / 2 := half_pos hliminf
  have hliminf_ev : ∀ᶠ n in atTop,
      c₀ / 2 ≤ (-t (n + 1) ^ 2 + t (n + 1) + t n ^ 2) / t (n + 1) := by
    have hbdd : IsBoundedUnder (· ≥ ·) atTop
        (fun k ↦ (-t k ^ 2 + t k + t (k - 1) ^ 2) / t k) :=
      ⟨0, eventually_map.mpr ((eventually_ge_atTop 1).mono fun k hk ↦
        (div_pos (ht.quad_slack_pos hk) (ht.pos k)).le)⟩
    have hc₀_lt : c₀ / 2 < c₀ := half_lt_self hliminf
    have hev := eventually_lt_of_lt_liminf hc₀_lt
    exact ((tendsto_add_atTop_nat 1).eventually hev).mono fun n hn ↦ by
      simpa only [Nat.add_sub_cancel] using hn.le
  set b : ℕ → ℝ := fun m ↦ t (k₀ + m) ^ 2 * ε (k₀ + m) * piSeq t k₀ (k₀ + m)
  have hb_mono : StrictMono b := by
    refine strictMono_nat_of_lt_succ fun m ↦ ?_
    set n := k₀ + m
    have hn : k₀ ≤ n := Nat.le_add_right k₀ m
    have h1 : 0 < t n ^ 2 * ε n := mul_pos (sq_pos_of_pos (ht.pos n)) (hε_pos n (by omega))
    have h2 : t n ^ 2 * ε n ≤ t (n + 1) ^ 2 * ε (n + 1) := by
      simpa only [Nat.add_sub_cancel] using hmono_t2e (n + 1) (by omega)
    have h3 : 0 < piSeq t k₀ n := piSeq_pos ht hk₀1 hn
    have h4 : piSeq t k₀ n < piSeq t k₀ (n + 1) :=
      piSeq_strictMonoOn ht hk₀1 hn (Nat.le_succ_of_le hn) (Nat.lt_succ_self n)
    dsimp only [b]
    rw [show k₀ + (m + 1) = n + 1 by omega]
    calc (t n ^ 2 * ε n) * piSeq t k₀ n ≤ (t (n + 1) ^ 2 * ε (n + 1)) * piSeq t k₀ n :=
          mul_le_mul_of_nonneg_right h2 h3.le
      _ < (t (n + 1) ^ 2 * ε (n + 1)) * piSeq t k₀ (n + 1) :=
          mul_lt_mul_of_pos_left h4 (h1.trans_le h2)
  have hb_top : Tendsto b atTop atTop := by
    have hpi_k₀ : 0 < piSeq t k₀ k₀ := piSeq_pos ht hk₀1 le_rfl
    have hshift_t2e : Tendsto (fun m ↦ t (k₀ + m) ^ 2 * ε (k₀ + m)) atTop atTop :=
      (htop_t2e.comp (tendsto_add_atTop_nat k₀)).congr fun m ↦ by
        dsimp only [Function.comp_def]
        rw [Nat.add_comm k₀ m]
    have hlow : Tendsto (fun m ↦ (t (k₀ + m) ^ 2 * ε (k₀ + m)) * piSeq t k₀ k₀) atTop atTop :=
      hshift_t2e.atTop_mul_const hpi_k₀
    refine tendsto_atTop_mono (fun m ↦ ?_) hlow
    have hpi_le : piSeq t k₀ k₀ ≤ piSeq t k₀ (k₀ + m) :=
      (piSeq_strictMonoOn ht hk₀1).monotoneOn
        (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (Nat.le_add_right k₀ m)) (Nat.le_add_right k₀ m)
    exact mul_le_mul_of_nonneg_left hpi_le
      (mul_nonneg (sq_nonneg _) (hε_pos (k₀ + m) (by omega)).le)
  have hb_diff_ge : ∀ m : ℕ,
      piSeq t k₀ (k₀ + m + 1) *
        ((-t (k₀ + m + 1) ^ 2 + t (k₀ + m + 1) + t (k₀ + m) ^ 2) * ε (k₀ + m)) ≤
      b (m + 1) - b m := fun m ↦ by
    set n := k₀ + m
    have hn : k₀ ≤ n := Nat.le_add_right k₀ m
    have hpi_eq : piSeq t k₀ n = (1 - alphaSeq t (n + 1)) * piSeq t k₀ (n + 1) := by
      have h := piSeq_mul_alphaSeq ht hk₀1 (Nat.lt_succ_of_le hn)
      have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
      rw [hsub] at h
      linarith
    have halpha_t : alphaSeq t (n + 1) * t n ^ 2 = -t (n + 1) ^ 2 + t (n + 1) + t n ^ 2 := by
      have hne := ht.ne_zero n
      rw [alphaSeq_def, Nat.add_sub_cancel]
      field_simp
    have hmono : t n ^ 2 * ε n ≤ t (n + 1) ^ 2 * ε (n + 1) := by
      simpa only [Nat.add_sub_cancel] using hmono_t2e (n + 1) (by omega)
    have hpi1_pos := piSeq_pos ht hk₀1 (Nat.le_succ_of_le hn)
    dsimp only [b]
    rw [show k₀ + (m + 1) = n + 1 by omega, hpi_eq]
    have hid : t (n + 1) ^ 2 * ε (n + 1) * piSeq t k₀ (n + 1) -
        t n ^ 2 * ε n * ((1 - alphaSeq t (n + 1)) * piSeq t k₀ (n + 1)) =
        piSeq t k₀ (n + 1) * ((t (n + 1) ^ 2 * ε (n + 1) - t n ^ 2 * ε n) +
          (alphaSeq t (n + 1) * t n ^ 2) * ε n) := by ring
    rw [hid, halpha_t]
    exact mul_le_mul_of_nonneg_left (by linarith) hpi1_pos.le
  set a₁ : ℕ → ℝ := fun m ↦ ∑ k ∈ Finset.Icc (k₀ + 1) (k₀ + m),
    s * t k ^ 2 * (ε k - ε (k + 1)) * piSeq t k₀ k * ‖xBar (k + 1)‖ ^ 2
  set a₂ : ℕ → ℝ := fun m ↦ ∑ k ∈ Finset.Icc (k₀ + 1) (k₀ + m),
    s * t k * ε k * piSeq t k₀ k * (‖xStar‖ ^ 2 - ‖xBar (k + 1)‖ ^ 2)
  have ha₁_diff : ∀ m : ℕ, a₁ (m + 1) - a₁ m =
      s * t (k₀ + m + 1) ^ 2 * (ε (k₀ + m + 1) - ε (k₀ + m + 2)) *
        piSeq t k₀ (k₀ + m + 1) * ‖xBar (k₀ + m + 2)‖ ^ 2 := fun m ↦ by
    dsimp only [a₁]
    rw [show k₀ + (m + 1) = (k₀ + m) + 1 by omega, icc_eq_insert_top (by omega),
      Finset.sum_insert (by simp)]
    ring
  have ha₂_diff : ∀ m : ℕ, a₂ (m + 1) - a₂ m =
      s * t (k₀ + m + 1) * ε (k₀ + m + 1) *
        piSeq t k₀ (k₀ + m + 1) * (‖xStar‖ ^ 2 - ‖xBar (k₀ + m + 2)‖ ^ 2) := fun m ↦ by
    dsimp only [a₂]
    rw [show k₀ + (m + 1) = (k₀ + m) + 1 by omega, icc_eq_insert_top (by omega),
      Finset.sum_insert (by simp)]
    ring
  have hev_liminf_m : ∀ᶠ m in atTop,
      c₀ / 2 ≤ (-t (k₀ + m + 1) ^ 2 + t (k₀ + m + 1) + t (k₀ + m) ^ 2) /
        t (k₀ + m + 1) :=
    ((tendsto_add_atTop_nat k₀).eventually hliminf_ev).mono fun m hm ↦ by
      simpa only [Nat.add_comm m k₀] using hm
  have hstolz1 : Tendsto (fun m ↦ (b m)⁻¹ • a₁ m) atTop (𝓝 0) := by
    refine Filter.tendsto_stolz_cesaro_atTop hb_mono hb_top ?_
    have hshift_diff : Tendsto (fun m ↦
        t (k₀ + m + 1) * (ε (k₀ + m + 1) - ε (k₀ + m + 2)) / ε (k₀ + m + 1)) atTop (𝓝 0) :=
      (hdiff_eps.comp (tendsto_add_atTop_nat (k₀ + 1))).congr fun m ↦ by
        dsimp only [Function.comp_def]
        ring_nf
    have hlim_rhs : Tendsto (fun m ↦ (s * ‖xStar‖ ^ 2 / (c₀ / 2)) *
        (t (k₀ + m + 1) * (ε (k₀ + m + 1) - ε (k₀ + m + 2)) / ε (k₀ + m + 1))) atTop (𝓝 0) := by
      simpa using hshift_diff.const_mul (s * ‖xStar‖ ^ 2 / (c₀ / 2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs ?_ ?_
    · refine Eventually.of_forall fun m ↦ ?_
      have hbd : 0 < b (m + 1) - b m := sub_pos.2 (hb_mono (Nat.lt_succ_self m))
      have heps : 0 ≤ ε (k₀ + m + 1) - ε (k₀ + m + 2) :=
        sub_nonneg.2 (hε_anti (Set.mem_Ici.2 (by omega)) (Set.mem_Ici.2 (by omega)) (Nat.le_succ _))
      have hpi : 0 ≤ piSeq t k₀ (k₀ + m + 1) := (piSeq_pos ht hk₀1 (by omega)).le
      rw [smul_eq_mul, ha₁_diff]
      positivity
    · filter_upwards [hev_liminf_m] with m hm
      set n := k₀ + m
      have hpi1_pos : 0 < piSeq t k₀ (n + 1) := piSeq_pos ht hk₀1 (by omega)
      have ht1_pos : 0 < t (n + 1) := ht.pos (n + 1)
      have hε0_pos : 0 < ε n := hε_pos n (by omega)
      have hε1_pos : 0 < ε (n + 1) := hε_pos (n + 1) (by omega)
      have heps_nn : 0 ≤ ε (n + 1) - ε (n + 2) :=
        sub_nonneg.2 (hε_anti (Set.mem_Ici.2 (by omega)) (Set.mem_Ici.2 (by omega)) (Nat.le_succ _))
      have hquad_ge : (c₀ / 2) * t (n + 1) ≤ -t (n + 1) ^ 2 + t (n + 1) + t n ^ 2 :=
        (le_div_iff₀ ht1_pos).1 hm
      have hden_pos : 0 < piSeq t k₀ (n + 1) * ((c₀ / 2) * t (n + 1) * ε n) := by positivity
      have hden_le : piSeq t k₀ (n + 1) * ((c₀ / 2) * t (n + 1) * ε n) ≤ b (m + 1) - b m :=
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hquad_ge hε0_pos.le)
          hpi1_pos.le).trans (hb_diff_ge m)
      have hxbar_sq := norm_tikhonovMinimizer_sq_le hprob (hε_pos (n + 2) (by omega)) hxStar
      have hnum_le : a₁ (m + 1) - a₁ m ≤
          s * t (n + 1) ^ 2 * (ε (n + 1) - ε (n + 2)) * piSeq t k₀ (n + 1) * ‖xStar‖ ^ 2 := by
        rw [ha₁_diff]
        exact mul_le_mul_of_nonneg_left hxbar_sq (by positivity)
      rw [smul_eq_mul, inv_mul_eq_div]
      calc (a₁ (m + 1) - a₁ m) / (b (m + 1) - b m)
          ≤ (s * t (n + 1) ^ 2 * (ε (n + 1) - ε (n + 2)) * piSeq t k₀ (n + 1) * ‖xStar‖ ^ 2) /
              (piSeq t k₀ (n + 1) * ((c₀ / 2) * t (n + 1) * ε n)) :=
            div_le_div₀ (by positivity) hnum_le hden_pos hden_le
        _ = (s * ‖xStar‖ ^ 2 / (c₀ / 2)) *
              (t (n + 1) * (ε (n + 1) - ε (n + 2)) / ε n) := by
            have hpi_ne := hpi1_pos.ne'
            have ht1_ne := ht1_pos.ne'
            field_simp
        _ ≤ (s * ‖xStar‖ ^ 2 / (c₀ / 2)) *
              (t (n + 1) * (ε (n + 1) - ε (n + 2)) / ε (n + 1)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact div_le_div_of_nonneg_left (by positivity) hε1_pos
              (hε_anti (Set.mem_Ici.2 (by omega)) (Set.mem_Ici.2 (by omega)) (Nat.le_succ n))
  have hstolz2 : Tendsto (fun m ↦ (b m)⁻¹ • a₂ m) atTop (𝓝 0) := by
    refine Filter.tendsto_stolz_cesaro_atTop hb_mono hb_top ?_
    have hnorm_lim : Tendsto (fun m ↦ ‖xStar‖ ^ 2 - ‖xBar (k₀ + m + 2)‖ ^ 2) atTop (𝓝 0) := by
      have hxbar_lim := tendsto_tikhonovMinimizer_minNormMinimizer hprob hε_pos hε_lim hxStar
      have hsq_lim : Tendsto (fun m ↦ ‖xBar (k₀ + m + 2)‖ ^ 2) atTop (𝓝 (‖xStar‖ ^ 2)) :=
        ((hxbar_lim.norm.pow 2).comp (tendsto_add_atTop_nat (k₀ + 2))).congr fun m ↦ by
          dsimp only [Function.comp_def, xBar]
          ring_nf
      have hsub := (tendsto_const_nhds (x := ‖xStar‖ ^ 2)).sub hsq_lim
      rwa [sub_self] at hsub
    have hlim_rhs : Tendsto (fun m ↦ (s / (c₀ / 2)) * (‖xStar‖ ^ 2 - ‖xBar (k₀ + m + 2)‖ ^ 2))
        atTop (𝓝 0) := by
      simpa using hnorm_lim.const_mul (s / (c₀ / 2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs ?_ ?_
    · refine Eventually.of_forall fun m ↦ ?_
      have hbd : 0 < b (m + 1) - b m := sub_pos.2 (hb_mono (Nat.lt_succ_self m))
      have hdiff_nn : 0 ≤ ‖xStar‖ ^ 2 - ‖xBar (k₀ + m + 2)‖ ^ 2 :=
        sub_nonneg.2 (norm_tikhonovMinimizer_sq_le hprob (hε_pos (k₀ + m + 2) (by omega)) hxStar)
      have hpi : 0 ≤ piSeq t k₀ (k₀ + m + 1) := (piSeq_pos ht hk₀1 (by omega)).le
      have ht1_nn : 0 ≤ t (k₀ + m + 1) := (ht.pos _).le
      have hε1_nn : 0 ≤ ε (k₀ + m + 1) := (hε_pos _ (by omega)).le
      rw [smul_eq_mul, ha₂_diff]
      positivity
    · filter_upwards [hev_liminf_m] with m hm
      set n := k₀ + m
      have hpi1_pos : 0 < piSeq t k₀ (n + 1) := piSeq_pos ht hk₀1 (by omega)
      have ht1_pos : 0 < t (n + 1) := ht.pos (n + 1)
      have hε0_pos : 0 < ε n := hε_pos n (by omega)
      have hε1_pos : 0 < ε (n + 1) := hε_pos (n + 1) (by omega)
      have hquad_ge : (c₀ / 2) * t (n + 1) ≤ -t (n + 1) ^ 2 + t (n + 1) + t n ^ 2 :=
        (le_div_iff₀ ht1_pos).1 hm
      have hden_pos : 0 < piSeq t k₀ (n + 1) * ((c₀ / 2) * t (n + 1) * ε n) := by positivity
      have hden_le : piSeq t k₀ (n + 1) * ((c₀ / 2) * t (n + 1) * ε n) ≤ b (m + 1) - b m :=
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hquad_ge hε0_pos.le)
          hpi1_pos.le).trans (hb_diff_ge m)
      have hdiff_nn : 0 ≤ ‖xStar‖ ^ 2 - ‖xBar (n + 2)‖ ^ 2 :=
        sub_nonneg.2 (norm_tikhonovMinimizer_sq_le hprob (hε_pos (n + 2) (by omega)) hxStar)
      rw [smul_eq_mul, inv_mul_eq_div, ha₂_diff]
      calc (s * t (n + 1) * ε (n + 1) * piSeq t k₀ (n + 1) *
              (‖xStar‖ ^ 2 - ‖xBar (n + 2)‖ ^ 2)) / (b (m + 1) - b m)
          ≤ (s * t (n + 1) * ε (n + 1) * piSeq t k₀ (n + 1) *
              (‖xStar‖ ^ 2 - ‖xBar (n + 2)‖ ^ 2)) /
              (piSeq t k₀ (n + 1) * ((c₀ / 2) * t (n + 1) * ε n)) :=
            div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
        _ = (s / (c₀ / 2)) * (ε (n + 1) / ε n) * (‖xStar‖ ^ 2 - ‖xBar (n + 2)‖ ^ 2) := by
            have hpi_ne := hpi1_pos.ne'
            have ht1_ne := ht1_pos.ne'
            field_simp
        _ ≤ (s / (c₀ / 2)) * 1 * (‖xStar‖ ^ 2 - ‖xBar (n + 2)‖ ^ 2) := by
            gcongr
            exact (div_le_one hε0_pos).2
              (hε_anti (Set.mem_Ici.2 (by omega)) (Set.mem_Ici.2 (by omega)) (Nat.le_succ n))
        _ = (s / (c₀ / 2)) * (‖xStar‖ ^ 2 - ‖xBar (n + 2)‖ ^ 2) := by ring
  set C : ℝ := piSeq t k₀ k₀ * E (k₀ + 1) - piSeq t k₀ k₀ * ‖xStar‖ ^ 2
  have hb_unshifted : Tendsto (fun n ↦ t n ^ 2 * ε n * piSeq t k₀ n) atTop atTop := by
    refine (tendsto_add_atTop_iff_nat k₀).1 ?_
    exact hb_top.congr fun m ↦ by dsimp only [b]; rw [Nat.add_comm m k₀]
  have hterm0 : Tendsto (fun n ↦ ‖xStar‖ ^ 2 / (t n ^ 2 * ε n)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := ‖xStar‖ ^ 2)).div_atTop htop_t2e
  have hterm1 : Tendsto (fun n ↦ a₁ (n - k₀) / b (n - k₀)) atTop (𝓝 0) := by
    refine (tendsto_add_atTop_iff_nat k₀).1 ?_
    simpa only [Nat.add_sub_cancel, smul_eq_mul, inv_mul_eq_div] using hstolz1
  have hterm2 : Tendsto (fun n ↦ a₂ (n - k₀) / b (n - k₀)) atTop (𝓝 0) := by
    refine (tendsto_add_atTop_iff_nat k₀).1 ?_
    simpa only [Nat.add_sub_cancel, smul_eq_mul, inv_mul_eq_div] using hstolz2
  have hterm3 : Tendsto (fun n ↦ C / (t n ^ 2 * ε n * piSeq t k₀ n)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := C)).div_atTop hb_unshifted
  have hsum_lim : Tendsto (fun n ↦ ‖xStar‖ ^ 2 / (t n ^ 2 * ε n) + a₁ (n - k₀) / b (n - k₀) +
      a₂ (n - k₀) / b (n - k₀) + C / (t n ^ 2 * ε n * piSeq t k₀ n)) atTop (𝓝 0) := by
    simpa using ((hterm0.add hterm1).add hterm2).add hterm3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop (k₀ + 1)] with n hn
    exact div_nonneg
      (energyFunctional_nonneg hprob hseq hs0 hε_pos xStar (by omega))
      (mul_nonneg (sq_nonneg _) (hε_pos n (by omega)).le)
  · filter_upwards [eventually_ge_atTop (k₀ + 1)] with n hn
    have htel := energyFunctional_le_telescoping hprob ht hseq hs0 hε_pos hε_anti hk₀1 hsL
      xStar hxStar hn
    have hden_pos : 0 < t n ^ 2 * ε n := mul_pos (sq_pos_of_pos (ht.pos n)) (hε_pos n (by omega))
    have hsub_add : k₀ + (n - k₀) = n := Nat.add_sub_cancel' (by omega)
    have hb_eq : b (n - k₀) = t n ^ 2 * ε n * piSeq t k₀ n := by
      dsimp only [b]; rw [hsub_add]
    have ha₁_eq : a₁ (n - k₀) = ∑ k ∈ Finset.Icc (k₀ + 1) n,
        s * t k ^ 2 * (ε k - ε (k + 1)) * piSeq t k₀ k * ‖xBar (k + 1)‖ ^ 2 := by
      dsimp only [a₁]; rw [hsub_add]
    have ha₂_eq : a₂ (n - k₀) = ∑ k ∈ Finset.Icc (k₀ + 1) n,
        s * t k * ε k * piSeq t k₀ k * (‖xStar‖ ^ 2 - ‖xBar (k + 1)‖ ^ 2) := by
      dsimp only [a₂]; rw [hsub_add]
    rw [hb_eq, ha₁_eq, ha₂_eq]
    calc E (n + 1) / (t n ^ 2 * ε n)
        ≤ (‖xStar‖ ^ 2 +
            (∑ k ∈ Finset.Icc (k₀ + 1) n,
              s * t k ^ 2 * (ε k - ε (k + 1)) * piSeq t k₀ k * ‖xBar (k + 1)‖ ^ 2) /
              piSeq t k₀ n +
            (∑ k ∈ Finset.Icc (k₀ + 1) n,
              s * t k * ε k * piSeq t k₀ k * (‖xStar‖ ^ 2 - ‖xBar (k + 1)‖ ^ 2)) /
              piSeq t k₀ n +
            C / piSeq t k₀ n) / (t n ^ 2 * ε n) :=
          div_le_div_of_nonneg_right htel hden_pos.le
      _ = ‖xStar‖ ^ 2 / (t n ^ 2 * ε n) +
            (∑ k ∈ Finset.Icc (k₀ + 1) n,
              s * t k ^ 2 * (ε k - ε (k + 1)) * piSeq t k₀ k * ‖xBar (k + 1)‖ ^ 2) /
              (t n ^ 2 * ε n * piSeq t k₀ n) +
            (∑ k ∈ Finset.Icc (k₀ + 1) n,
              s * t k * ε k * piSeq t k₀ k * (‖xStar‖ ^ 2 - ‖xBar (k + 1)‖ ^ 2)) /
              (t n ^ 2 * ε n * piSeq t k₀ n) +
            C / (t n ^ 2 * ε n * piSeq t k₀ n) := by
          simp only [add_div, div_div, mul_comm (piSeq t k₀ n)]

/-- **Strong convergence and fast rates for `(TIREPROG)` (, `L347-538`)**:
under condition `(T)`, `s ≤ 1 / (L + ε_{k₀})`, `liminf (-t_k^2 + t_k + t_{k-1}^2) / t_k > 0`,
monotone divergence `t_k^2 ε_k ↑ +∞`, and `t_k (ε_k - ε_{k+1}) / ε_k → 0`, the iterates `(x_k)` and
`(y_k)` converge strongly to the minimal-norm minimizer `x^*`, with `o(t_n^2 ε_n)` Lyapunov energy
decay, `o(ε_k)` Tikhonov objective gap, `O(ε_k)` composite suboptimality, and `o(√ε_k)` step
velocity, extrapolation gap, and subgradient residual rates. -/
theorem strong_convergence_and_rates {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal} {g : H → ℝ} {gradG : H → H}
    {L s : ℝ} {t ε : ℕ → ℝ} {x y : ℕ → H}
    (hprob : IsCompositeConvexProblem f g gradG L) (ht : IsConditionT t)
    (hseq : IsTireprogSeq t gradG f s ε x y) (hs0 : 0 < s)
    (hε_pos : ∀ k, 1 ≤ k → 0 < ε k) (hε_anti : AntitoneOn ε (Set.Ici 1))
    (hε_lim : Tendsto ε atTop (𝓝 0))
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (hsL : s ≤ 1 / (L + ε k₀))
    (hliminf : 0 < Filter.liminf (fun k ↦ (-t k ^ 2 + t k + t (k - 1) ^ 2) / t k) atTop)
    (hmono_t2e : ∀ k, max k₀ 2 ≤ k → t (k - 1) ^ 2 * ε (k - 1) ≤ t k ^ 2 * ε k)
    (htop_t2e : Tendsto (fun k ↦ t k ^ 2 * ε k) atTop atTop)
    (hdiff_eps : Tendsto (fun k ↦ t k * (ε k - ε (k + 1)) / ε k) atTop (𝓝 0)) :
    let xStar := minNormMinimizer g f
    let xBar := tikhonovMinimizer g f ε
    Tendsto (fun n ↦ energyFunctional g f t ε s x y xBar xStar (n + 1) / (t n ^ 2 * ε n))
        atTop (𝓝 0) ∧
      Tendsto (fun k ↦ (tikhonovObj g f ε k (x k) - tikhonovObj g f ε k (xBar k)) / ε k)
        atTop (𝓝 0) ∧
      Asymptotics.IsBigO atTop
        (fun k ↦ TauCeti.compositeObj g f (x k) - TauCeti.compositeObj g f xStar) ε ∧
      Tendsto x atTop (𝓝 xStar) ∧
      Tendsto (fun k ↦ ‖x k - x (k - 1)‖ / Real.sqrt (ε k)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖x k - y k‖ / Real.sqrt (ε k)) atTop (𝓝 0) ∧
      Tendsto y atTop (𝓝 xStar) ∧
      ∃ u : ℕ → H,
        (∀ k, k₀ + 1 ≤ k →
          u k - gradG (x k) ∈ TauCeti.subdifferential (innerₗ H) f (x k)) ∧
        Tendsto (fun k ↦ ‖u k‖ / Real.sqrt (ε k)) atTop (𝓝 0) := by
  dsimp only
  set k₀' : ℕ := max k₀ 2
  have hk₀'1 : 1 ≤ k₀' := by omega
  have hk₀'2 : 2 ≤ k₀' := le_max_right k₀ 2
  have hk₀_le : k₀ ≤ k₀' := le_max_left k₀ 2
  have hLk₀' : 0 < L + ε k₀' := add_pos_of_nonneg_of_pos hprob.2.2.2.2.1.nonneg (hε_pos k₀' hk₀'1)
  have hsL' : s ≤ 1 / (L + ε k₀') :=
    hsL.trans (one_div_le_one_div_of_le hLk₀'
      (by linarith [hε_anti (Set.mem_Ici.2 hk₀) (Set.mem_Ici.2 hk₀'1) hk₀_le]))
  set xStar := minNormMinimizer g f
  have hxStar : IsMinNormMinimizer g f xStar := minNormMinimizer_spec hprob
  set xBar := tikhonovMinimizer g f ε
  set E := energyFunctional g f t ε s x y xBar xStar
  have hE_rate := energyFunctional_div_tendsto_zero hprob ht hseq hs0 hε_pos hε_anti hε_lim
    hk₀'2 hsL' hliminf (fun k hk ↦ hmono_t2e k (by omega)) htop_t2e hdiff_eps
  have htop_t : Tendsto t atTop atTop :=
    tendsto_atTop_of_tendsto_sq_mul_eps_atTop ht hε_pos hε_lim htop_t2e
  have ht_succ_div : Tendsto (fun n ↦ t (n + 1) / t n) atTop (𝓝 1) :=
    ((ht.tendsto_div_prev_one htop_t).comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
      dsimp only [Function.comp_def]
      rw [Nat.add_sub_cancel]
  have heps_ratio_le : ∀ n, k₀' ≤ n → ε n / ε (n + 1) ≤ (t (n + 1) / t n) ^ 2 := fun n hn ↦ by
    have h1 := by simpa only [Nat.add_sub_cancel] using hmono_t2e (n + 1) (by omega)
    have hε1_pos : 0 < ε (n + 1) := hε_pos (n + 1) (by omega)
    have htn_ne : t n ≠ 0 := ht.ne_zero n
    rw [div_pow, div_le_div_iff₀ hε1_pos (sq_pos_of_pos (ht.pos n))]
    nlinarith
  have heps_ratio_ev : ∀ᶠ n in atTop, ε n / ε (n + 1) ≤ 2 := by
    have hsq_lim : Tendsto (fun n ↦ (t (n + 1) / t n) ^ 2) atTop (𝓝 1) := by
      simpa using ht_succ_div.pow 2
    filter_upwards [eventually_ge_atTop k₀',
      hsq_lim.eventually (gt_mem_nhds one_lt_two)] with n hn h2
    exact (heps_ratio_le n hn).trans h2.le
  have hF_succ_div_prev : Tendsto (fun n ↦
      (tikhonovObj g f ε (n + 1) (x (n + 1)) - tikhonovObj g f ε (n + 1) (xBar (n + 1))) / ε n)
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun n ↦ (1 / (2 * s)) * (E (n + 1) / (t n ^ 2 * ε n))) atTop (𝓝 0) := by
      simpa using hE_rate.const_mul (1 / (2 * s))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [eventually_ge_atTop k₀'] with n hn
      exact div_nonneg (tikhonovObj_sub_nonneg hprob (hε_pos (n + 1) (by omega))
        (apply_x_ne_top_of_two_le hprob hseq hs0 (k := n + 1) (by omega)))
        (hε_pos n (by omega)).le
    · filter_upwards [eventually_ge_atTop k₀'] with n hn
      have htn_pos : 0 < t n := ht.pos n
      have hεn_pos : 0 < ε n := hε_pos n (by omega)
      have hE_ge : 2 * s * t n ^ 2 *
          (tikhonovObj g f ε (n + 1) (x (n + 1)) - tikhonovObj g f ε (n + 1) (xBar (n + 1))) ≤
          E (n + 1) := by
        dsimp only [E]; rw [energyFunctional_def, Nat.add_sub_cancel]
        linarith [sq_nonneg ‖etaSeq t x y (n + 1) - xStar‖]
      have htn_ne := htn_pos.ne'
      have hs_ne := hs0.ne'
      calc (tikhonovObj g f ε (n + 1) (x (n + 1)) -
              tikhonovObj g f ε (n + 1) (xBar (n + 1))) / ε n
          = (1 / (2 * s)) * ((2 * s * t n ^ 2 *
              (tikhonovObj g f ε (n + 1) (x (n + 1)) - tikhonovObj g f ε (n + 1) (xBar (n + 1)))) /
              (t n ^ 2 * ε n)) := by field_simp
        _ ≤ (1 / (2 * s)) * (E (n + 1) / (t n ^ 2 * ε n)) := by gcongr
  have hF_rate : Tendsto (fun k ↦
      (tikhonovObj g f ε k (x k) - tikhonovObj g f ε k (xBar k)) / ε k) atTop (𝓝 0) := by
    refine (tendsto_add_atTop_iff_nat 1).1 ?_
    have hlim : Tendsto (fun n ↦ 2 * ((tikhonovObj g f ε (n + 1) (x (n + 1)) -
        tikhonovObj g f ε (n + 1) (xBar (n + 1))) / ε n)) atTop (𝓝 0) := by
      simpa using hF_succ_div_prev.const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [eventually_ge_atTop k₀'] with n hn
      exact div_nonneg (tikhonovObj_sub_nonneg hprob (hε_pos (n + 1) (by omega))
        (apply_x_ne_top_of_two_le hprob hseq hs0 (k := n + 1) (by omega)))
        (hε_pos (n + 1) (by omega)).le
    · filter_upwards [eventually_ge_atTop k₀', heps_ratio_ev] with n hn hr
      have hdiff := tikhonovObj_sub_nonneg hprob (hε_pos (n + 1) (by omega))
        (apply_x_ne_top_of_two_le hprob hseq hs0 (k := n + 1) (by omega))
      have hε1_ne := (hε_pos (n + 1) (by omega)).ne'
      have hε0_ne := (hε_pos n (by omega)).ne'
      calc (tikhonovObj g f ε (n + 1) (x (n + 1)) -
              tikhonovObj g f ε (n + 1) (xBar (n + 1))) / ε (n + 1)
          = ((tikhonovObj g f ε (n + 1) (x (n + 1)) -
              tikhonovObj g f ε (n + 1) (xBar (n + 1))) / ε n) * (ε n / ε (n + 1)) := by
            field_simp
        _ ≤ ((tikhonovObj g f ε (n + 1) (x (n + 1)) -
              tikhonovObj g f ε (n + 1) (xBar (n + 1))) / ε n) * 2 :=
            mul_le_mul_of_nonneg_left hr (div_nonneg hdiff (hε_pos n (by omega)).le)
        _ = 2 * ((tikhonovObj g f ε (n + 1) (x (n + 1)) -
              tikhonovObj g f ε (n + 1) (xBar (n + 1))) / ε n) := by ring
  have hcomp_bigO : Asymptotics.IsBigO atTop
      (fun k ↦ TauCeti.compositeObj g f (x k) - TauCeti.compositeObj g f xStar) ε := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1 + ‖xStar‖ ^ 2 / 2, ?_⟩
    filter_upwards [eventually_ge_atTop k₀',
      hF_rate.eventually (gt_mem_nhds zero_lt_one)] with k hk hF1
    have hεk_pos : 0 < ε k := hε_pos k (by omega)
    have hdom := apply_x_ne_top_of_two_le hprob hseq hs0 (k := k) (by omega)
    have hxStar_dom := ne_top_of_mem_argminComposite hprob.1 hxStar.1
    have hnonneg : 0 ≤ TauCeti.compositeObj g f (x k) - TauCeti.compositeObj g f xStar := by
      have hmin := mem_argminComposite_iff.1 hxStar.1 (x k)
      rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hprob.1.ne_bot xStar) hxStar_dom,
        TauCeti.erealCompositeObj_eq_coe_compositeObj (hprob.1.ne_bot (x k)) hdom,
        EReal.coe_le_coe_iff] at hmin
      linarith
    have hgap_le : tikhonovObj g f ε k (x k) - tikhonovObj g f ε k (xBar k) ≤ ε k :=
      ((div_lt_one hεk_pos).1 hF1).le
    have hub := compositeObj_sub_minNormMinimizer_le hprob hεk_pos (x := x k) hxStar
    change TauCeti.compositeObj (fun z ↦ g z + ε k / 2 * ‖z‖ ^ 2) f (x k) -
      TauCeti.compositeObj (fun z ↦ g z + ε k / 2 * ‖z‖ ^ 2) f
        (tikhonovMinimizer g f ε k) ≤ ε k at hgap_le
    rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg hεk_pos.le]
    nlinarith
  have hx_lim : Tendsto x atTop (𝓝 xStar) :=
    tendsto_of_div_tikhonovObj_sub_tendsto_zero hprob hε_pos hε_lim hxStar
      ((eventually_ge_atTop 2).mono fun k hk ↦ apply_x_ne_top_of_two_le hprob hseq hs0 hk)
      hF_rate
  have hsqrt_t2e_top : Tendsto (fun n ↦ t n * Real.sqrt (ε n)) atTop atTop := by
    have hsqrt_top : Tendsto (fun n ↦ Real.sqrt (t n ^ 2 * ε n)) atTop atTop :=
      tendsto_atTop.2 fun B ↦ by
        filter_upwards [htop_t2e.eventually_gt_atTop ((max B 0) ^ 2)] with n hn
        exact (le_max_left B 0).trans (Real.lt_sqrt_of_sq_lt hn).le
    refine hsqrt_top.congr fun n ↦ ?_
    rw [Real.sqrt_mul (sq_nonneg (t n)), Real.sqrt_sq (ht.pos n).le]
  have heta_rate : Tendsto (fun n ↦ ‖etaSeq t x y (n + 1) - xStar‖ / (t n * Real.sqrt (ε n)))
      atTop (𝓝 0) := by
    have hsq_lim : Tendsto (fun n ↦
        (‖etaSeq t x y (n + 1) - xStar‖ / (t n * Real.sqrt (ε n))) ^ 2) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hE_rate
        (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
      filter_upwards [eventually_ge_atTop k₀'] with n hn
      have hdiff := tikhonovObj_sub_nonneg hprob (hε_pos (n + 1) (by omega))
        (apply_x_ne_top_of_two_le hprob hseq hs0 (k := n + 1) (by omega))
      have hE_ge : ‖etaSeq t x y (n + 1) - xStar‖ ^ 2 ≤ E (n + 1) := by
        dsimp only [E]; rw [energyFunctional_def, Nat.add_sub_cancel]
        have : 0 ≤ 2 * s * t n ^ 2 * (tikhonovObj g f ε (n + 1) (x (n + 1)) -
            tikhonovObj g f ε (n + 1) (xBar (n + 1))) :=
          mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) hdiff
        linarith
      have hsq_den : (t n * Real.sqrt (ε n)) ^ 2 = t n ^ 2 * ε n := by
        rw [mul_pow, Real.sq_sqrt (hε_pos n (by omega)).le]
      rw [div_pow, hsq_den]
      exact div_le_div_of_nonneg_right hE_ge (mul_nonneg (sq_nonneg _) (hε_pos n (by omega)).le)
    have hrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    simp only [Function.comp_def, Real.sqrt_zero] at hrt
    refine hrt.congr fun n ↦ ?_
    exact Real.sqrt_sq (div_nonneg (norm_nonneg _)
      (mul_nonneg (ht.pos n).le (Real.sqrt_nonneg _)))
  have hvel_succ_prev : Tendsto (fun n ↦ ‖x (n + 1) - x n‖ / Real.sqrt (ε n)) atTop (𝓝 0) := by
    have hx_div_lim : Tendsto (fun n ↦ ‖x (n + 1) - xStar‖ / (t n * Real.sqrt (ε n)))
        atTop (𝓝 0) :=
      ((tendsto_add_atTop_iff_nat 1).2 (tendsto_iff_norm_sub_tendsto_zero.1 hx_lim)).div_atTop
        hsqrt_t2e_top
    have ht_ratio_lim : Tendsto (fun n ↦ (t n - 1) / t n) atTop (𝓝 1) := by
      have hinv : Tendsto (fun n ↦ 1 / t n) atTop (𝓝 0) :=
        (tendsto_const_nhds (x := (1 : ℝ))).div_atTop htop_t
      have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
      rw [sub_zero] at hsub
      refine hsub.congr fun n ↦ ?_
      have hne := ht.ne_zero n
      field_simp
    have hprod_lim : Tendsto (fun n ↦
        ((t n - 1) / t n) * (‖x (n + 1) - x n‖ / Real.sqrt (ε n))) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using heta_rate.add hx_div_lim) ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have : 0 ≤ (t n - 1) / t n := div_nonneg (by linarith [ht.one_lt hn]) (ht.pos n).le
        positivity
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hid := etaSeq_sub_eq_velocity_add ht hseq xStar (Nat.le_add_left 1 n)
        rw [Nat.add_sub_cancel] at hid
        have hvel_eq : (t n - 1) • (x (n + 1) - x n) =
            (etaSeq t x y (n + 1) - xStar) - (x (n + 1) - xStar) := by
          rw [hid]; abel
        have htn_pos := ht.pos n
        have hε_rt_pos := Real.sqrt_pos.2 (hε_pos n hn)
        have hnorm_vel : (t n - 1) * ‖x (n + 1) - x n‖ ≤
            ‖etaSeq t x y (n + 1) - xStar‖ + ‖x (n + 1) - xStar‖ := by
          have h1 : ‖(t n - 1) • (x (n + 1) - x n)‖ = (t n - 1) * ‖x (n + 1) - x n‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by linarith [ht.one_lt hn])]
          rw [← h1, hvel_eq]
          exact norm_sub_le _ _
        calc ((t n - 1) / t n) * (‖x (n + 1) - x n‖ / Real.sqrt (ε n))
            = ((t n - 1) * ‖x (n + 1) - x n‖) / (t n * Real.sqrt (ε n)) := by ring
          _ ≤ (‖etaSeq t x y (n + 1) - xStar‖ + ‖x (n + 1) - xStar‖) /
                (t n * Real.sqrt (ε n)) :=
              div_le_div_of_nonneg_right hnorm_vel (by positivity)
          _ = ‖etaSeq t x y (n + 1) - xStar‖ / (t n * Real.sqrt (ε n)) +
                ‖x (n + 1) - xStar‖ / (t n * Real.sqrt (ε n)) := add_div _ _ _
    have h1 := ht_ratio_lim.inv₀ one_ne_zero
    rw [inv_one] at h1
    have hmul := h1.mul hprod_lim
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hsub_ne : t n - 1 ≠ 0 := sub_ne_zero.2 (ht.one_lt hn).ne'
    have htn_ne : t n ≠ 0 := ht.ne_zero n
    field_simp
  have hvel_rate : Tendsto (fun k ↦ ‖x k - x (k - 1)‖ / Real.sqrt (ε k)) atTop (𝓝 0) := by
    refine (tendsto_add_atTop_iff_nat 1).1 ?_
    have hsucc := tendsto_div_sqrt_eps_succ_of_prev (fun _ ↦ norm_nonneg _) hε_pos
      heps_ratio_ev hvel_succ_prev
    simpa only [Nat.add_sub_cancel] using hsucc
  have hxy_rate : Tendsto (fun k ↦ ‖x k - y k‖ / Real.sqrt (ε k)) atTop (𝓝 0) := by
    have hinert_lim := ht.tendsto_inertial_one htop_t
    have hx_norm_lim : Tendsto (fun k ↦ ‖x k‖) atTop (𝓝 ‖xStar‖) := hx_lim.norm
    have hx_t2e_lim : Tendsto (fun k ↦ ‖x k‖ / (t k * Real.sqrt (ε k))) atTop (𝓝 0) :=
      hx_norm_lim.div_atTop hsqrt_t2e_top
    have hlim : Tendsto (fun k ↦
        |(t k - 1) * (t (k - 1) - 1) / t (k - 1) ^ 2| *
          (‖x k - x (k - 1)‖ / Real.sqrt (ε k)) +
        1 * (‖x k‖ / (t k * Real.sqrt (ε k)))) atTop (𝓝 0) := by
      have h1 := hinert_lim.abs.mul hvel_rate
      have h2 := hx_t2e_lim.const_mul (1 : ℝ)
      simpa using h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hyk := (hseq k hk).1
    have hdiff_eq : x k - y k =
        -((t k - 1) * (t (k - 1) - 1) / t (k - 1) ^ 2) • (x k - x (k - 1)) +
          (alphaSeq t k / t k) • x k := by
      rw [hyk, tireprogStepY_def, alphaSeq_def, div_div]
      module
    have halpha_nn : 0 ≤ alphaSeq t k := (ht.alphaSeq_pos hk).le
    have halpha_le : alphaSeq t k ≤ 1 := (ht.alphaSeq_lt_one hk).le
    have htk_pos := ht.pos k
    have hnorm_xy : ‖x k - y k‖ ≤
        |(t k - 1) * (t (k - 1) - 1) / t (k - 1) ^ 2| * ‖x k - x (k - 1)‖ +
          (alphaSeq t k / t k) * ‖x k‖ := by
      rw [hdiff_eq]
      calc ‖-((t k - 1) * (t (k - 1) - 1) / t (k - 1) ^ 2) • (x k - x (k - 1)) +
              (alphaSeq t k / t k) • x k‖
          ≤ ‖-((t k - 1) * (t (k - 1) - 1) / t (k - 1) ^ 2) • (x k - x (k - 1))‖ +
              ‖(alphaSeq t k / t k) • x k‖ := norm_add_le _ _
        _ = |(t k - 1) * (t (k - 1) - 1) / t (k - 1) ^ 2| * ‖x k - x (k - 1)‖ +
              (alphaSeq t k / t k) * ‖x k‖ := by
            rw [neg_smul, norm_neg, norm_smul, norm_smul, Real.norm_eq_abs,
              Real.norm_of_nonneg (div_nonneg halpha_nn htk_pos.le)]
    have hrt_pos := Real.sqrt_pos.2 (hε_pos k hk)
    have hsecond : (alphaSeq t k / t k) * (‖x k‖ / Real.sqrt (ε k)) ≤
        1 * (‖x k‖ / (t k * Real.sqrt (ε k))) := by
      have heq : (alphaSeq t k / t k) * (‖x k‖ / Real.sqrt (ε k)) =
          alphaSeq t k * (‖x k‖ / (t k * Real.sqrt (ε k))) := by
        rw [div_mul_div_comm, mul_comm (t k), mul_div_assoc]
      rw [heq]
      exact mul_le_mul_of_nonneg_right halpha_le
        (div_nonneg (norm_nonneg _) (mul_nonneg htk_pos.le hrt_pos.le))
    calc ‖x k - y k‖ / Real.sqrt (ε k)
        ≤ (|(t k - 1) * (t (k - 1) - 1) / t (k - 1) ^ 2| * ‖x k - x (k - 1)‖ +
            (alphaSeq t k / t k) * ‖x k‖) / Real.sqrt (ε k) :=
          div_le_div_of_nonneg_right hnorm_xy hrt_pos.le
      _ = |(t k - 1) * (t (k - 1) - 1) / t (k - 1) ^ 2| *
            (‖x k - x (k - 1)‖ / Real.sqrt (ε k)) +
          (alphaSeq t k / t k) * (‖x k‖ / Real.sqrt (ε k)) := by
            rw [add_div, mul_div_assoc, mul_div_assoc, mul_div_assoc]
      _ ≤ |(t k - 1) * (t (k - 1) - 1) / t (k - 1) ^ 2| *
            (‖x k - x (k - 1)‖ / Real.sqrt (ε k)) +
          1 * (‖x k‖ / (t k * Real.sqrt (ε k))) := add_le_add le_rfl hsecond
  have hy_lim : Tendsto y atTop (𝓝 xStar) := by
    have hsqrt_eps : Tendsto (fun k ↦ Real.sqrt (ε k)) atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp hε_lim
      simpa only [Function.comp_def, Real.sqrt_zero] using h
    have hdiff_norm : Tendsto (fun k ↦ ‖x k - y k‖) atTop (𝓝 0) := by
      have hmul := hxy_rate.mul hsqrt_eps
      rw [zero_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hrt_ne : Real.sqrt (ε k) ≠ 0 := (Real.sqrt_pos.2 (hε_pos k hk)).ne'
      exact div_mul_cancel₀ _ hrt_ne
    have hdiff0 : Tendsto (fun k ↦ x k - y k) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.2 (by simpa using hdiff_norm)
    simpa using hx_lim.sub hdiff0
  refine ⟨hE_rate, hF_rate, hcomp_bigO, hx_lim, hvel_rate, hxy_rate, hy_lim, ?_⟩
  let u : ℕ → H := fun k ↦ match k with
    | 0 => 0
    | n + 1 => (1 / s) • (y n - x (n + 1)) + (gradG (x (n + 1)) - gradG (y n)) - ε n • y n
  refine ⟨u, ?_, ?_⟩
  · intro k hk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ k)
    have hn1 : 1 ≤ n + 1 := Nat.le_add_left 1 n
    have hγ : 0 < Real.toNNReal s := Real.toNNReal_pos.2 hs0
    have hγ_coe : (Real.toNNReal s : ℝ) = s := Real.coe_toNNReal s hs0.le
    have hstep := (hseq (n + 1) hn1).2
    have hmem := TauCeti.gradMapping_sub_mem_subdifferential
      (fun z ↦ gradG z + ε (n + 1) • z) hprob.1 hprob.2.1 hprob.2.2.1 hγ (y (n + 1))
    rw [TauCeti.gradMapping_of_pos _ _ hγ (y (n + 1)), hγ_coe, ← one_div] at hmem
    change (1 / s) • (y (n + 1) - tireprogStepX gradG f s ε (n + 1) (y (n + 1))) -
      (gradG (y (n + 1)) + ε (n + 1) • y (n + 1)) ∈
      TauCeti.subdifferential (innerₗ H) f
        (tireprogStepX gradG f s ε (n + 1) (y (n + 1))) at hmem
    rw [← hstep] at hmem
    have hu_eq : u (n + 2) - gradG (x (n + 2)) =
        (1 / s) • (y (n + 1) - x (n + 2)) - (gradG (y (n + 1)) + ε (n + 1) • y (n + 1)) := by
      dsimp only [u]
      abel
    rwa [hu_eq]
  · refine (tendsto_add_atTop_iff_nat 1).1 ?_
    have hsqrt_eps : Tendsto (fun n ↦ Real.sqrt (ε n)) atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp hε_lim
      simpa only [Function.comp_def, Real.sqrt_zero] using h
    have hu_prev : Tendsto (fun n ↦ ‖u (n + 1)‖ / Real.sqrt (ε n)) atTop (𝓝 0) := by
      have hsum_lim : Tendsto (fun n ↦
          (1 / s + L) * (‖x n - y n‖ / Real.sqrt (ε n) + ‖x (n + 1) - x n‖ / Real.sqrt (ε n)) +
          Real.sqrt (ε n) * ‖y n‖) atTop (𝓝 0) := by
        have h1 := (hxy_rate.add hvel_succ_prev).const_mul (1 / s + L)
        have h2 := hsqrt_eps.mul hy_lim.norm
        simpa using h1.add h2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
        (Eventually.of_forall fun _ ↦ div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hrt_pos := Real.sqrt_pos.2 (hε_pos n hn)
      have hL_nn : 0 ≤ L := hprob.2.2.2.2.1.nonneg
      have hLip := hprob.2.2.2.2.1.lipschitz (x (n + 1)) (y n)
      have htri : ‖y n - x (n + 1)‖ ≤ ‖x n - y n‖ + ‖x (n + 1) - x n‖ := by
        have : y n - x (n + 1) = -(x n - y n) - (x (n + 1) - x n) := by abel
        rw [this]
        exact (norm_sub_le _ _).trans (by rw [norm_neg])
      have hu_norm : ‖u (n + 1)‖ ≤
          (1 / s + L) * (‖x n - y n‖ + ‖x (n + 1) - x n‖) + ε n * ‖y n‖ := by
        dsimp only [u]
        calc ‖(1 / s) • (y n - x (n + 1)) + (gradG (x (n + 1)) - gradG (y n)) - ε n • y n‖
            ≤ ‖(1 / s) • (y n - x (n + 1)) + (gradG (x (n + 1)) - gradG (y n))‖ +
                ‖ε n • y n‖ := norm_sub_le _ _
          _ ≤ ‖(1 / s) • (y n - x (n + 1))‖ + ‖gradG (x (n + 1)) - gradG (y n)‖ +
                ‖ε n • y n‖ := by gcongr; exact norm_add_le _ _
          _ ≤ (1 / s) * ‖y n - x (n + 1)‖ + L * ‖x (n + 1) - y n‖ + ε n * ‖y n‖ := by
              rw [norm_smul, Real.norm_of_nonneg (by positivity),
                norm_smul, Real.norm_of_nonneg (hε_pos n hn).le]
              gcongr
          _ = (1 / s + L) * ‖y n - x (n + 1)‖ + ε n * ‖y n‖ := by
              rw [norm_sub_rev (x (n + 1)) (y n)]; ring
          _ ≤ (1 / s + L) * (‖x n - y n‖ + ‖x (n + 1) - x n‖) + ε n * ‖y n‖ := by
              gcongr
      calc ‖u (n + 1)‖ / Real.sqrt (ε n)
          ≤ ((1 / s + L) * (‖x n - y n‖ + ‖x (n + 1) - x n‖) + ε n * ‖y n‖) /
              Real.sqrt (ε n) := div_le_div_of_nonneg_right hu_norm hrt_pos.le
        _ = (1 / s + L) * (‖x n - y n‖ / Real.sqrt (ε n) +
              ‖x (n + 1) - x n‖ / Real.sqrt (ε n)) +
            Real.sqrt (ε n) * ‖y n‖ := by
          rw [add_div, mul_div_assoc, add_div, mul_div_right_comm, Real.div_sqrt]
    exact tendsto_div_sqrt_eps_succ_of_prev (fun _ ↦ norm_nonneg _) hε_pos heps_ratio_ev hu_prev

end StrongConvergence

/-! ### Fast objective rates when `t_k^2 ε_k` is bounded -/

section FastRates

private lemma energyFunctional_bdd_of_divergent_pi {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal} {g : H → ℝ} {gradG : H → H}
    {L s : ℝ} {t ε : ℕ → ℝ} {x y : ℕ → H}
    (hprob : IsCompositeConvexProblem f g gradG L) (ht : IsConditionT t)
    (hseq : IsTireprogSeq t gradG f s ε x y) (hs0 : 0 < s)
    (hε_pos : ∀ k, 1 ≤ k → 0 < ε k) (hε_anti : AntitoneOn ε (Set.Ici 1))
    {k₀ : ℕ} (hk₀ : 2 ≤ k₀) (hsL : s ≤ 1 / (L + ε k₀))
    (hpi_top : Tendsto (piSeq t k₀) atTop atTop)
    (hO1 : Asymptotics.IsBigO atTop (fun k ↦ t k ^ 2 * (ε k - ε (k + 1))) (alphaSeq t))
    (hO2 : Asymptotics.IsBigO atTop (fun k ↦ t k * ε k) (alphaSeq t)) :
    ∃ M > 0, ∀ n, k₀ + 1 ≤ n →
      energyFunctional g f t ε s x y
        (tikhonovMinimizer g f ε) (minNormMinimizer g f) (n + 1) ≤ M := by
  set xStar := minNormMinimizer g f
  set xBar := tikhonovMinimizer g f ε
  set E := energyFunctional g f t ε s x y xBar xStar
  have hk₀1 : 1 ≤ k₀ := by omega
  have hxStar : IsMinNormMinimizer g f xStar := minNormMinimizer_spec hprob
  obtain ⟨C₁, hC₁⟩ := Asymptotics.isBigO_iff.1 hO1
  obtain ⟨C₂, hC₂⟩ := Asymptotics.isBigO_iff.1 hO2
  set b : ℕ → ℝ := fun m ↦ piSeq t k₀ (k₀ + m)
  have hb_mono : StrictMono b := strictMono_nat_of_lt_succ fun m ↦ by
    have hm : k₀ ≤ k₀ + m := Nat.le_add_right k₀ m
    exact piSeq_strictMonoOn ht hk₀1 hm (Nat.le_succ_of_le hm) (by omega)
  have hb_top : Tendsto b atTop atTop :=
    (hpi_top.comp (tendsto_add_atTop_nat k₀)).congr fun m ↦ by
      dsimp only [b, Function.comp_def]
      rw [Nat.add_comm k₀ m]
  set a₁ : ℕ → ℝ := fun m ↦ ∑ k ∈ Finset.Icc (k₀ + 1) (k₀ + m),
    s * t k ^ 2 * (ε k - ε (k + 1)) * piSeq t k₀ k * ‖xBar (k + 1)‖ ^ 2
  set a₂ : ℕ → ℝ := fun m ↦ ∑ k ∈ Finset.Icc (k₀ + 1) (k₀ + m),
    s * t k * ε k * piSeq t k₀ k * (‖xStar‖ ^ 2 - ‖xBar (k + 1)‖ ^ 2)
  have hb_succ_sub : ∀ m : ℕ, b (m + 1) - b m =
      piSeq t k₀ (k₀ + m + 1) * alphaSeq t (k₀ + m + 1) := fun m ↦ by
    dsimp only [b]
    rw [show k₀ + (m + 1) = (k₀ + m) + 1 by omega,
      piSeq_mul_alphaSeq ht hk₀1 (by omega : k₀ < (k₀ + m) + 1), Nat.add_sub_cancel]
  have ha₁_diff : ∀ m : ℕ, a₁ (m + 1) - a₁ m =
      s * (t (k₀ + m + 1) ^ 2 * (ε (k₀ + m + 1) - ε (k₀ + m + 2))) *
        piSeq t k₀ (k₀ + m + 1) * ‖xBar (k₀ + m + 2)‖ ^ 2 := fun m ↦ by
    dsimp only [a₁]
    rw [show k₀ + (m + 1) = (k₀ + m) + 1 by omega, icc_eq_insert_top (by omega),
      Finset.sum_insert (by simp)]; ring
  have ha₂_diff : ∀ m : ℕ, a₂ (m + 1) - a₂ m =
      s * (t (k₀ + m + 1) * ε (k₀ + m + 1)) * piSeq t k₀ (k₀ + m + 1) *
        (‖xStar‖ ^ 2 - ‖xBar (k₀ + m + 2)‖ ^ 2) := fun m ↦ by
    dsimp only [a₂]
    rw [show k₀ + (m + 1) = (k₀ + m) + 1 by omega, icc_eq_insert_top (by omega),
      Finset.sum_insert (by simp)]; ring
  have hq1_bdd : IsBoundedUnder (· ≤ ·) atTop (fun m ↦ a₁ m / b m) := by
    have hq_up : IsBoundedUnder (· ≤ ·) atTop
        (fun m ↦ (a₁ (m + 1) - a₁ m) / (b (m + 1) - b m)) := by
      refine ⟨max C₁ 0 * s * ‖xStar‖ ^ 2, eventually_map.mpr ?_⟩
      filter_upwards [(tendsto_add_atTop_nat (k₀ + 1)).eventually hC₁] with m hm
      rw [show m + (k₀ + 1) = k₀ + m + 1 by omega] at hm
      set n := k₀ + m
      have hα_pos : 0 < alphaSeq t (n + 1) := ht.alphaSeq_pos (by omega)
      have hpi_pos : 0 < piSeq t k₀ (n + 1) := piSeq_pos ht hk₀1 (by omega)
      have heps_nn : 0 ≤ ε (n + 1) - ε (n + 2) :=
        sub_nonneg.2 (hε_anti (Set.mem_Ici.2 (by omega)) (Set.mem_Ici.2 (by omega)) (Nat.le_succ _))
      have hm' : t (n + 1) ^ 2 * (ε (n + 1) - ε (n + 2)) ≤ max C₁ 0 * alphaSeq t (n + 1) := by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) heps_nn),
          Real.norm_of_nonneg hα_pos.le] at hm
        exact hm.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ 0) hα_pos.le)
      have hxbar_sq := norm_tikhonovMinimizer_sq_le hprob (hε_pos (n + 2) (by omega)) hxStar
      rw [ha₁_diff, hb_succ_sub]
      calc (s * (t (n + 1) ^ 2 * (ε (n + 1) - ε (n + 2))) * piSeq t k₀ (n + 1) *
              ‖xBar (n + 2)‖ ^ 2) / (piSeq t k₀ (n + 1) * alphaSeq t (n + 1))
          ≤ (s * (max C₁ 0 * alphaSeq t (n + 1)) * piSeq t k₀ (n + 1) * ‖xStar‖ ^ 2) /
              (piSeq t k₀ (n + 1) * alphaSeq t (n + 1)) := by gcongr
        _ = max C₁ 0 * s * ‖xStar‖ ^ 2 := by
            have hpi_ne := hpi_pos.ne'; have hα_ne := hα_pos.ne'; field_simp
    have hq_lo : IsBoundedUnder (· ≥ ·) atTop
        (fun m ↦ (a₁ (m + 1) - a₁ m) / (b (m + 1) - b m)) := by
      refine ⟨0, eventually_map.mpr (Eventually.of_forall fun m ↦ ?_)⟩
      have hb_pos : 0 < b (m + 1) - b m := sub_pos.2 (hb_mono (Nat.lt_succ_self m))
      have heps_nn : 0 ≤ ε (k₀ + m + 1) - ε (k₀ + m + 2) :=
        sub_nonneg.2 (hε_anti (Set.mem_Ici.2 (by omega)) (Set.mem_Ici.2 (by omega)) (Nat.le_succ _))
      have hpi_nn : 0 ≤ piSeq t k₀ (k₀ + m + 1) := (piSeq_pos ht hk₀1 (by omega)).le
      rw [ha₁_diff]; positivity
    exact (Filter.stolz_cesaro_liminf_limsup_bounds hb_mono hb_top hq_up hq_lo).1.1
  have hq2_bdd : IsBoundedUnder (· ≤ ·) atTop (fun m ↦ a₂ m / b m) := by
    have hq_up : IsBoundedUnder (· ≤ ·) atTop
        (fun m ↦ (a₂ (m + 1) - a₂ m) / (b (m + 1) - b m)) := by
      refine ⟨max C₂ 0 * s * ‖xStar‖ ^ 2, eventually_map.mpr ?_⟩
      filter_upwards [(tendsto_add_atTop_nat (k₀ + 1)).eventually hC₂] with m hm
      rw [show m + (k₀ + 1) = k₀ + m + 1 by omega] at hm
      set n := k₀ + m
      have hα_pos : 0 < alphaSeq t (n + 1) := ht.alphaSeq_pos (by omega)
      have hpi_pos : 0 < piSeq t k₀ (n + 1) := piSeq_pos ht hk₀1 (by omega)
      have hm' : t (n + 1) * ε (n + 1) ≤ max C₂ 0 * alphaSeq t (n + 1) := by
        rw [Real.norm_of_nonneg (mul_nonneg (ht.pos _).le (hε_pos _ (by omega)).le),
          Real.norm_of_nonneg hα_pos.le] at hm
        exact hm.trans (mul_le_mul_of_nonneg_right (le_max_left C₂ 0) hα_pos.le)
      have hdiff_nn : 0 ≤ ‖xStar‖ ^ 2 - ‖xBar (n + 2)‖ ^ 2 :=
        sub_nonneg.2 (norm_tikhonovMinimizer_sq_le hprob (hε_pos (n + 2) (by omega)) hxStar)
      rw [ha₂_diff, hb_succ_sub]
      calc (s * (t (n + 1) * ε (n + 1)) * piSeq t k₀ (n + 1) *
              (‖xStar‖ ^ 2 - ‖xBar (n + 2)‖ ^ 2)) /
              (piSeq t k₀ (n + 1) * alphaSeq t (n + 1))
          ≤ (s * (max C₂ 0 * alphaSeq t (n + 1)) * piSeq t k₀ (n + 1) * ‖xStar‖ ^ 2) /
              (piSeq t k₀ (n + 1) * alphaSeq t (n + 1)) := by
            gcongr; exact sub_le_self (‖xStar‖ ^ 2) (sq_nonneg (‖xBar (n + 2)‖))
        _ = max C₂ 0 * s * ‖xStar‖ ^ 2 := by
            have hpi_ne := hpi_pos.ne'; have hα_ne := hα_pos.ne'; field_simp
    have hq_lo : IsBoundedUnder (· ≥ ·) atTop
        (fun m ↦ (a₂ (m + 1) - a₂ m) / (b (m + 1) - b m)) := by
      refine ⟨0, eventually_map.mpr (Eventually.of_forall fun m ↦ ?_)⟩
      have hb_pos : 0 < b (m + 1) - b m := sub_pos.2 (hb_mono (Nat.lt_succ_self m))
      have hdiff_nn : 0 ≤ ‖xStar‖ ^ 2 - ‖xBar (k₀ + m + 2)‖ ^ 2 :=
        sub_nonneg.2 (norm_tikhonovMinimizer_sq_le hprob (hε_pos (k₀ + m + 2) (by omega)) hxStar)
      have hpi_nn : 0 ≤ piSeq t k₀ (k₀ + m + 1) := (piSeq_pos ht hk₀1 (by omega)).le
      have ht1_nn : 0 ≤ t (k₀ + m + 1) := (ht.pos _).le
      have hε1_nn : 0 ≤ ε (k₀ + m + 1) := (hε_pos _ (by omega)).le
      rw [ha₂_diff]; positivity
    exact (Filter.stolz_cesaro_liminf_limsup_bounds hb_mono hb_top hq_up hq_lo).1.1
  obtain ⟨B₁, hB₁⟩ := hq1_bdd
  obtain ⟨B₂, hB₂⟩ := hq2_bdd
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1
    ((eventually_map.1 hB₁).and (eventually_map.1 hB₂))
  set U₁ : ℝ := max B₁ (∑ i ∈ Finset.range M₀, |a₁ i / b i| : ℝ)
  set U₂ : ℝ := max B₂ (∑ i ∈ Finset.range M₀, |a₂ i / b i| : ℝ)
  have ha₁_all : ∀ m : ℕ, a₁ m / b m ≤ U₁ := fun m ↦ by
    by_cases hm : M₀ ≤ m
    · exact (hM₀ m hm).1.trans (le_max_left _ _)
    · exact ((le_abs_self _).trans (Finset.single_le_sum (f := fun i ↦ |a₁ i / b i|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.2 (by omega)))).trans (le_max_right _ _)
  have ha₂_all : ∀ m : ℕ, a₂ m / b m ≤ U₂ := fun m ↦ by
    by_cases hm : M₀ ≤ m
    · exact (hM₀ m hm).2.trans (le_max_left _ _)
    · exact ((le_abs_self _).trans (Finset.single_le_sum (f := fun i ↦ |a₂ i / b i|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.2 (by omega)))).trans (le_max_right _ _)
  set C : ℝ := piSeq t k₀ k₀ * E (k₀ + 1) - piSeq t k₀ k₀ * ‖xStar‖ ^ 2
  have hpi_k₀ : 0 < piSeq t k₀ k₀ := piSeq_pos ht hk₀1 le_rfl
  refine ⟨max 1 (‖xStar‖ ^ 2 + U₁ + U₂ + |C| / piSeq t k₀ k₀), by positivity, fun n hn ↦ ?_⟩
  have htel := energyFunctional_le_telescoping hprob ht hseq hs0 hε_pos hε_anti hk₀1 hsL
    xStar hxStar hn
  have hsub_add : k₀ + (n - k₀) = n := Nat.add_sub_cancel' (Nat.le_of_succ_le hn)
  have hpi_le : piSeq t k₀ k₀ ≤ piSeq t k₀ n :=
    (piSeq_strictMonoOn ht hk₀1).monotoneOn (Set.mem_Ici.2 le_rfl)
      (Set.mem_Ici.2 (Nat.le_of_succ_le hn)) (Nat.le_of_succ_le hn)
  have hC_le : C / piSeq t k₀ n ≤ |C| / piSeq t k₀ k₀ :=
    (div_le_div_of_nonneg_right (le_abs_self C) (hpi_k₀.trans_le hpi_le).le).trans
      (div_le_div_of_nonneg_left (abs_nonneg C) hpi_k₀ hpi_le)
  have hb_eq : b (n - k₀) = piSeq t k₀ n := by dsimp only [b]; rw [hsub_add]
  have ha₁_eq : a₁ (n - k₀) = ∑ k ∈ Finset.Icc (k₀ + 1) n,
      s * t k ^ 2 * (ε k - ε (k + 1)) * piSeq t k₀ k * ‖xBar (k + 1)‖ ^ 2 := by
    dsimp only [a₁]; rw [hsub_add]
  have ha₂_eq : a₂ (n - k₀) = ∑ k ∈ Finset.Icc (k₀ + 1) n,
      s * t k * ε k * piSeq t k₀ k * (‖xStar‖ ^ 2 - ‖xBar (k + 1)‖ ^ 2) := by
    dsimp only [a₂]; rw [hsub_add]
  have h1 := ha₁_all (n - k₀)
  have h2 := ha₂_all (n - k₀)
  rw [hb_eq, ha₁_eq] at h1
  rw [hb_eq, ha₂_eq] at h2
  exact (by linarith : E (n + 1) ≤ ‖xStar‖ ^ 2 + U₁ + U₂ + |C| / piSeq t k₀ k₀).trans
    (le_max_right _ _)

private lemma energyFunctional_bdd_of_summable {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal} {g : H → ℝ} {gradG : H → H}
    {L s : ℝ} {t ε : ℕ → ℝ} {x y : ℕ → H}
    (hprob : IsCompositeConvexProblem f g gradG L) (ht : IsConditionT t)
    (hseq : IsTireprogSeq t gradG f s ε x y) (hs0 : 0 < s)
    (hε_pos : ∀ k, 1 ≤ k → 0 < ε k) (hε_anti : AntitoneOn ε (Set.Ici 1))
    {k₀ : ℕ} (hk₀ : 2 ≤ k₀) (hsL : s ≤ 1 / (L + ε k₀))
    (hpi_bdd : BddAbove (Set.range (piSeq t k₀)))
    (hsum1 : Summable (fun k ↦ t k ^ 2 * (ε k - ε (k + 1))))
    (hsum2 : Summable (fun k ↦ t k * ε k)) :
    ∃ M > 0, ∀ n, k₀ + 1 ≤ n →
      energyFunctional g f t ε s x y
        (tikhonovMinimizer g f ε) (minNormMinimizer g f) (n + 1) ≤ M := by
  set xBar := tikhonovMinimizer g f ε
  set xStar := minNormMinimizer g f
  set E := energyFunctional g f t ε s x y xBar xStar
  have hxStar : IsMinNormMinimizer g f xStar := minNormMinimizer_spec hprob
  have hk₀1 : 1 ≤ k₀ := by omega
  obtain ⟨P, hP⟩ := hpi_bdd
  have hpi_le_P : ∀ k, piSeq t k₀ k ≤ P := fun k ↦ hP ⟨k, rfl⟩
  have hpi_k₀ : 0 < piSeq t k₀ k₀ := piSeq_pos ht hk₀1 le_rfl
  have hP_pos : 0 < P := hpi_k₀.trans_le (hpi_le_P k₀)
  set g₁ : ℕ → ℝ := fun m ↦ t (m + 1) ^ 2 * (ε (m + 1) - ε (m + 2))
  set g₂ : ℕ → ℝ := fun m ↦ t (m + 1) * ε (m + 1)
  have hg₁_sum : Summable g₁ := (summable_nat_add_iff 1).2 hsum1
  have hg₂_sum : Summable g₂ := (summable_nat_add_iff 1).2 hsum2
  have hg₁_nn : ∀ m, 0 ≤ g₁ m := fun m ↦ mul_nonneg (sq_nonneg _)
    (sub_nonneg.2 (hε_anti (Set.mem_Ici.2 (by omega)) (Set.mem_Ici.2 (by omega)) (Nat.le_succ _)))
  have hg₂_nn : ∀ m, 0 ≤ g₂ m := fun m ↦
    mul_nonneg (ht.pos (m + 1)).le (hε_pos (m + 1) (by omega)).le
  set C : ℝ := piSeq t k₀ k₀ * E (k₀ + 1) - piSeq t k₀ k₀ * ‖xStar‖ ^ 2
  set M₀ : ℝ := ‖xStar‖ ^ 2 +
    (s * P * ‖xStar‖ ^ 2 * ∑' m, g₁ m) / piSeq t k₀ k₀ +
    (s * P * ‖xStar‖ ^ 2 * ∑' m, g₂ m) / piSeq t k₀ k₀ + |C| / piSeq t k₀ k₀
  refine ⟨max 1 M₀, by positivity, fun n hn ↦ ?_⟩
  have htel := energyFunctional_le_telescoping hprob ht hseq hs0 hε_pos hε_anti hk₀1 hsL
    xStar hxStar hn
  have hpi_le : piSeq t k₀ k₀ ≤ piSeq t k₀ n :=
    (piSeq_strictMonoOn ht hk₀1).monotoneOn (Set.mem_Ici.2 le_rfl)
      (Set.mem_Ici.2 (Nat.le_of_succ_le hn)) (Nat.le_of_succ_le hn)
  have hpin_pos : 0 < piSeq t k₀ n := hpi_k₀.trans_le hpi_le
  have himg : Finset.image (fun m ↦ m + 1) (Finset.Icc k₀ (n - 1)) = Finset.Icc (k₀ + 1) n := by
    ext k; simp only [Finset.mem_image, Finset.mem_Icc]
    exact ⟨by rintro ⟨m, ⟨_, _⟩, rfl⟩; omega,
      fun hk ↦ ⟨k - 1, ⟨by omega, by omega⟩, Nat.sub_add_cancel (by omega)⟩⟩
  have hS1_le : ∑ k ∈ Finset.Icc (k₀ + 1) n,
      s * t k ^ 2 * (ε k - ε (k + 1)) * piSeq t k₀ k * ‖xBar (k + 1)‖ ^ 2 ≤
      s * P * ‖xStar‖ ^ 2 * ∑' m, g₁ m := by
    calc ∑ k ∈ Finset.Icc (k₀ + 1) n,
          s * t k ^ 2 * (ε k - ε (k + 1)) * piSeq t k₀ k * ‖xBar (k + 1)‖ ^ 2
        ≤ ∑ k ∈ Finset.Icc (k₀ + 1) n,
            (s * P * ‖xStar‖ ^ 2) * (t k ^ 2 * (ε k - ε (k + 1))) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_ge : k₀ ≤ k := by have := (Finset.mem_Icc.1 hk).1; omega
          have heps_nn : 0 ≤ ε k - ε (k + 1) := sub_nonneg.2
            (hε_anti (Set.mem_Ici.2 (by omega)) (Set.mem_Ici.2 (by omega)) (Nat.le_succ k))
          have hpi_nn : 0 ≤ piSeq t k₀ k := (piSeq_pos ht hk₀1 hk_ge).le
          have hxbar_sq := norm_tikhonovMinimizer_sq_le hprob (hε_pos (k + 1) (by omega)) hxStar
          calc s * t k ^ 2 * (ε k - ε (k + 1)) * piSeq t k₀ k * ‖xBar (k + 1)‖ ^ 2
              ≤ s * t k ^ 2 * (ε k - ε (k + 1)) * P * ‖xStar‖ ^ 2 := by
                gcongr; exact hpi_le_P k
            _ = (s * P * ‖xStar‖ ^ 2) * (t k ^ 2 * (ε k - ε (k + 1))) := by ring
      _ = (s * P * ‖xStar‖ ^ 2) * ∑ m ∈ Finset.Icc k₀ (n - 1), g₁ m := by
          rw [← Finset.mul_sum, ← himg, Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
      _ ≤ (s * P * ‖xStar‖ ^ 2) * ∑' m, g₁ m := by
          gcongr; exact hg₁_sum.sum_le_tsum (Finset.Icc k₀ (n - 1)) (fun m _ ↦ hg₁_nn m)
  have hS2_le : ∑ k ∈ Finset.Icc (k₀ + 1) n,
      s * t k * ε k * piSeq t k₀ k * (‖xStar‖ ^ 2 - ‖xBar (k + 1)‖ ^ 2) ≤
      s * P * ‖xStar‖ ^ 2 * ∑' m, g₂ m := by
    calc ∑ k ∈ Finset.Icc (k₀ + 1) n,
          s * t k * ε k * piSeq t k₀ k * (‖xStar‖ ^ 2 - ‖xBar (k + 1)‖ ^ 2)
        ≤ ∑ k ∈ Finset.Icc (k₀ + 1) n, (s * P * ‖xStar‖ ^ 2) * (t k * ε k) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_ge : k₀ ≤ k := by have := (Finset.mem_Icc.1 hk).1; omega
          have hpi_nn : 0 ≤ piSeq t k₀ k := (piSeq_pos ht hk₀1 hk_ge).le
          have hdiff_nn : 0 ≤ ‖xStar‖ ^ 2 - ‖xBar (k + 1)‖ ^ 2 :=
            sub_nonneg.2 (norm_tikhonovMinimizer_sq_le hprob (hε_pos (k + 1) (by omega)) hxStar)
          calc s * t k * ε k * piSeq t k₀ k * (‖xStar‖ ^ 2 - ‖xBar (k + 1)‖ ^ 2)
              ≤ s * t k * ε k * P * ‖xStar‖ ^ 2 := by
                have h1 : s * t k * ε k * piSeq t k₀ k ≤ s * t k * ε k * P :=
                  mul_le_mul_of_nonneg_left (hpi_le_P k)
                    (mul_nonneg (mul_nonneg hs0.le (ht.pos k).le) (hε_pos k (by omega)).le)
                exact mul_le_mul h1 (sub_le_self _ (sq_nonneg _)) hdiff_nn
                  (mul_nonneg
                    (mul_nonneg (mul_nonneg hs0.le (ht.pos k).le) (hε_pos k (by omega)).le)
                    hP_pos.le)
            _ = (s * P * ‖xStar‖ ^ 2) * (t k * ε k) := by ring
      _ = (s * P * ‖xStar‖ ^ 2) * ∑ m ∈ Finset.Icc k₀ (n - 1), g₂ m := by
          rw [← Finset.mul_sum, ← himg, Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
      _ ≤ (s * P * ‖xStar‖ ^ 2) * ∑' m, g₂ m := by
          gcongr; exact hg₂_sum.sum_le_tsum (Finset.Icc k₀ (n - 1)) (fun m _ ↦ hg₂_nn m)
  have hS1_nn : 0 ≤ s * P * ‖xStar‖ ^ 2 * ∑' m, g₁ m :=
    mul_nonneg (by positivity) (tsum_nonneg hg₁_nn)
  have hS2_nn : 0 ≤ s * P * ‖xStar‖ ^ 2 * ∑' m, g₂ m :=
    mul_nonneg (by positivity) (tsum_nonneg hg₂_nn)
  have hq1 := (div_le_div_of_nonneg_right hS1_le hpin_pos.le).trans
    (div_le_div_of_nonneg_left hS1_nn hpi_k₀ hpi_le)
  have hq2 := (div_le_div_of_nonneg_right hS2_le hpin_pos.le).trans
    (div_le_div_of_nonneg_left hS2_nn hpi_k₀ hpi_le)
  have hq3 : C / piSeq t k₀ n ≤ |C| / piSeq t k₀ k₀ :=
    (div_le_div_of_nonneg_right (le_abs_self C) hpin_pos.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg C) hpi_k₀ hpi_le)
  exact (by linarith : E (n + 1) ≤ M₀).trans (le_max_right _ _)

/-- **Fast objective rates (, , `L541-596`)**:
when either `(a)` $\pi_k \to +\infty$ with $t_k^2 (\varepsilon_k - \varepsilon_{k+1}) =
\mathcal{O}(\alpha_k)$ and $t_k \varepsilon_k = \mathcal{O}(\alpha_k)$, or `(b)` $(\pi_k)$ is
bounded above with $\sum_k t_k^2 (\varepsilon_k - \varepsilon_{k+1}) < +\infty$ and
$\sum_k t_k \varepsilon_k < +\infty$, the Lyapunov energy $E_{n+1}$ is uniformly bounded above,
$F_k(x_k) - F_k(\bar{x}_k) = \mathcal{O}(1 / t_{k-1}^2)$, and
$(f + g)(x_k) - \min(f + g) = \mathcal{O}(1 / t_{k-1}^2 + \varepsilon_k)$. -/
theorem fast_energy_rates {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal} {g : H → ℝ} {gradG : H → H}
    {L s : ℝ} {t ε : ℕ → ℝ} {x y : ℕ → H}
    (hprob : IsCompositeConvexProblem f g gradG L) (ht : IsConditionT t)
    (hseq : IsTireprogSeq t gradG f s ε x y) (hs0 : 0 < s)
    (hε_pos : ∀ k, 1 ≤ k → 0 < ε k) (hε_anti : AntitoneOn ε (Set.Ici 1))
    (_hε_lim : Tendsto ε atTop (𝓝 0))
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (hsL : s ≤ 1 / (L + ε k₀))
    (hcases :
      (Tendsto (piSeq t k₀) atTop atTop ∧
        Asymptotics.IsBigO atTop (fun k ↦ t k ^ 2 * (ε k - ε (k + 1))) (alphaSeq t) ∧
        Asymptotics.IsBigO atTop (fun k ↦ t k * ε k) (alphaSeq t)) ∨
      (BddAbove (Set.range (piSeq t k₀)) ∧
        Summable (fun k ↦ t k ^ 2 * (ε k - ε (k + 1))) ∧
        Summable (fun k ↦ t k * ε k))) :
    let xStar := minNormMinimizer g f
    let xBar := tikhonovMinimizer g f ε
    (∃ M > 0, ∀ n, k₀ + 1 ≤ n →
        energyFunctional g f t ε s x y xBar xStar (n + 1) ≤ M) ∧
      Asymptotics.IsBigO atTop
        (fun k ↦ tikhonovObj g f ε k (x k) - tikhonovObj g f ε k (xBar k))
        (fun k ↦ 1 / t (k - 1) ^ 2) ∧
      Asymptotics.IsBigO atTop
        (fun k ↦ TauCeti.compositeObj g f (x k) - TauCeti.compositeObj g f xStar)
        (fun k ↦ 1 / t (k - 1) ^ 2 + ε k) := by
  dsimp only
  set k₀' : ℕ := max k₀ 2
  have hk₀'1 : 1 ≤ k₀' := by omega
  have hk₀'2 : 2 ≤ k₀' := le_max_right k₀ 2
  have hk₀_le : k₀ ≤ k₀' := le_max_left k₀ 2
  have hLk₀' : 0 < L + ε k₀' := add_pos_of_nonneg_of_pos hprob.2.2.2.2.1.nonneg (hε_pos k₀' hk₀'1)
  have hsL' : s ≤ 1 / (L + ε k₀') :=
    hsL.trans (one_div_le_one_div_of_le hLk₀'
      (by linarith [hε_anti (Set.mem_Ici.2 hk₀) (Set.mem_Ici.2 hk₀'1) hk₀_le]))
  have hpi_rel : ∃ c > 0, ∀ k, k₀' ≤ k → piSeq t k₀ k = c * piSeq t k₀' k := by
    rcases Nat.eq_or_lt_of_le hk₀ with rfl | hk₀_gt
    · refine ⟨(1 - alphaSeq t 1)⁻¹, inv_pos.2 (by linarith [ht.alphaSeq_lt_one le_rfl]), ?_⟩
      intro k hk
      have hk0' : k₀' = 2 := rfl
      simp only [hk0'] at hk ⊢
      rw [piSeq_def, piSeq_def, show Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.prod_insert (by simp), mul_inv]
    · have hk₀'eq : k₀' = k₀ := max_eq_left (by omega)
      refine ⟨1, zero_lt_one, fun k _ ↦ by rw [hk₀'eq, one_mul]⟩
  obtain ⟨c, hc_pos, hpi_scale⟩ := hpi_rel
  set xStar := minNormMinimizer g f
  have hxStar : IsMinNormMinimizer g f xStar := minNormMinimizer_spec hprob
  set xBar := tikhonovMinimizer g f ε
  have hEbdd' : ∃ M' > 0, ∀ n, k₀' + 1 ≤ n →
      energyFunctional g f t ε s x y xBar xStar (n + 1) ≤ M' := by
    rcases hcases with ⟨hpi_top, hO1, hO2⟩ | ⟨hpi_bdd, hsum1, hsum2⟩
    · refine energyFunctional_bdd_of_divergent_pi hprob ht hseq hs0 hε_pos hε_anti hk₀'2 hsL'
        ?_ hO1 hO2
      refine (hpi_top.atTop_div_const hc_pos).congr' ?_
      filter_upwards [eventually_ge_atTop k₀'] with k hk
      rw [hpi_scale k hk, mul_div_cancel_left₀ _ hc_pos.ne']
    · refine energyFunctional_bdd_of_summable hprob ht hseq hs0 hε_pos hε_anti hk₀'2 hsL'
        ?_ hsum1 hsum2
      obtain ⟨P, hP⟩ := hpi_bdd
      refine ⟨max (P / c) (∑ i ∈ Finset.range k₀', |piSeq t k₀' i|), ?_⟩
      rintro _ ⟨k, rfl⟩
      by_cases hk : k₀' ≤ k
      · exact ((le_div_iff₀ hc_pos).2
          (by rw [mul_comm, ← hpi_scale k hk]; exact hP ⟨k, rfl⟩)).trans (le_max_left _ _)
      · exact ((le_abs_self _).trans (Finset.single_le_sum (f := fun i ↦ |piSeq t k₀' i|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.2 (by omega)))).trans (le_max_right _ _)
  obtain ⟨M', hM'_pos, hM'⟩ := hEbdd'
  set M : ℝ := max M' (∑ n ∈ Finset.Icc (k₀ + 1) k₀',
    |energyFunctional g f t ε s x y xBar xStar (n + 1)|)
  have hM_pos : 0 < M := hM'_pos.trans_le (le_max_left _ _)
  have hM : ∀ n, k₀ + 1 ≤ n →
      energyFunctional g f t ε s x y xBar xStar (n + 1) ≤ M := fun n hn ↦ by
    by_cases hn' : k₀' + 1 ≤ n
    · exact (hM' n hn').trans (le_max_left _ _)
    · have hmem : n ∈ Finset.Icc (k₀ + 1) k₀' := Finset.mem_Icc.2 ⟨hn, by omega⟩
      exact ((le_abs_self _).trans (Finset.single_le_sum
        (f := fun m ↦ |energyFunctional g f t ε s x y xBar xStar (m + 1)|)
        (fun _ _ ↦ abs_nonneg _) hmem)).trans (le_max_right _ _)
  have hF_bound : ∀ k, k₀ + 2 ≤ k →
      tikhonovObj g f ε k (x k) - tikhonovObj g f ε k (xBar k) ≤
        M / (2 * s) * (1 / t (k - 1) ^ 2) := fun k hk ↦ by
    have hk1 : 1 ≤ k := by omega
    set n := k - 1
    have hn_eq : n + 1 = k := Nat.sub_add_cancel hk1
    have hE_ge : 2 * s * t n ^ 2 *
        (tikhonovObj g f ε k (x k) - tikhonovObj g f ε k (xBar k)) ≤
        energyFunctional g f t ε s x y xBar xStar (n + 1) := by
      rw [energyFunctional_def, Nat.add_sub_cancel, hn_eq]
      linarith [sq_nonneg ‖etaSeq t x y k - xStar‖]
    have htn_pos := ht.pos n
    have h1 : 2 * s * t n ^ 2 *
        (tikhonovObj g f ε k (x k) - tikhonovObj g f ε k (xBar k)) ≤ M :=
      hE_ge.trans (hM n (by omega))
    rw [div_mul_eq_mul_div, mul_one_div, div_div, le_div_iff₀ (by positivity)]
    linarith [show (tikhonovObj g f ε k (x k) - tikhonovObj g f ε k (xBar k)) *
        (2 * s * t n ^ 2) =
      2 * s * t n ^ 2 * (tikhonovObj g f ε k (x k) - tikhonovObj g f ε k (xBar k)) by ring]
  refine ⟨⟨M, hM_pos, hM⟩, ?_, ?_⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨M / (2 * s), ?_⟩
    filter_upwards [eventually_ge_atTop (k₀ + 2)] with k hk
    have hdiff := tikhonovObj_sub_nonneg hprob (hε_pos k (by omega))
      (apply_x_ne_top_of_two_le hprob hseq hs0 (k := k) (by omega))
    rw [Real.norm_of_nonneg hdiff, Real.norm_of_nonneg (one_div_nonneg.2 (sq_nonneg _))]
    exact hF_bound k hk
  · rw [Asymptotics.isBigO_iff]
    refine ⟨max (M / (2 * s)) (‖xStar‖ ^ 2 / 2), ?_⟩
    filter_upwards [eventually_ge_atTop (k₀ + 2)] with k hk
    have hdom := apply_x_ne_top_of_two_le hprob hseq hs0 (k := k) (by omega)
    have hxStar_dom := ne_top_of_mem_argminComposite hprob.1 hxStar.1
    have hnonneg : 0 ≤ TauCeti.compositeObj g f (x k) - TauCeti.compositeObj g f xStar := by
      have hmin := mem_argminComposite_iff.1 hxStar.1 (x k)
      rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hprob.1.ne_bot xStar) hxStar_dom,
        TauCeti.erealCompositeObj_eq_coe_compositeObj (hprob.1.ne_bot (x k)) hdom,
        EReal.coe_le_coe_iff] at hmin
      linarith
    have hF_le := hF_bound k hk
    have hub := compositeObj_sub_minNormMinimizer_le hprob (hε_pos k (by omega)) (x := x k) hxStar
    change TauCeti.compositeObj (fun z ↦ g z + ε k / 2 * ‖z‖ ^ 2) f (x k) -
      TauCeti.compositeObj (fun z ↦ g z + ε k / 2 * ‖z‖ ^ 2) f
        (tikhonovMinimizer g f ε k) ≤ M / (2 * s) * (1 / t (k - 1) ^ 2) at hF_le
    rw [Real.norm_of_nonneg hnonneg,
      Real.norm_of_nonneg (add_nonneg (one_div_nonneg.2 (sq_nonneg _)) (hε_pos k (by omega)).le)]
    set Cmax := max (M / (2 * s)) (‖xStar‖ ^ 2 / 2)
    have h1 : M / (2 * s) * (1 / t (k - 1) ^ 2) ≤ Cmax * (1 / t (k - 1) ^ 2) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (one_div_nonneg.2 (sq_nonneg _))
    have h2 : ε k / 2 * ‖xStar‖ ^ 2 ≤ Cmax * ε k := by
      have : ε k / 2 * ‖xStar‖ ^ 2 = (‖xStar‖ ^ 2 / 2) * ε k := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (hε_pos k (by omega)).le
    linarith [show Cmax * (1 / t (k - 1) ^ 2 + ε k) =
      Cmax * (1 / t (k - 1) ^ 2) + Cmax * ε k by ring]

end FastRates

end Papers.arxiv_2407_10350

end
