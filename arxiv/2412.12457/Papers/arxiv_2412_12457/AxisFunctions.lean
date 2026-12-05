module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sultan Aitzhan, David M. Ambrose, "Local
   well-posedness of the Benjamin-Ono equation with spatially quasiperiodic data",
   arXiv:2412.12457, https://arxiv.org/abs/2412.12457. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2412_12457.AveragedIntegrals
public import Papers.arxiv_2412_12457.SobolevCalculus

/-!
# Single-Axis Quasiperiodic Functions and Failure of the Algebra Property

This module formalizes the Introduction discussion (`L110–129`, `\eqref{FourierSeriesExpansion1}`)
of Aitzhan–Ambrose (`arXiv:2412.12457v1`):

1. Isometric embedding `QPSobolev.axisEmbed` of single-frequency periodic Sobolev spaces
   `QPSobolev 1 s` along coordinate axes in `QPSobolev N s`, and sums `QPSobolev.sumAxisFunctions`.
2. Pointwise evaluation identities `QPSobolev.eval_axisEmbed` and
   `QPSobolev.eval_sumAxisFunctions`.
3. Refutations showing that sums of axis-periodic functions fail to form an algebra (`L117`),
   both in `QPSobolev N s` for all $N \ge 2$, $s > N / 2$
   (`QPSobolev.exists_axisSum_mul_not_axisSum`) and pointwise on $\mathbb{R}$ for
   $\cos x + \cos(\sqrt{2}\, x)$ (`QPSobolev.exists_axisSum_eval_sq_not_axisSum_eval`).

## Source correspondence

Formalizes Introduction (`\eqref{FourierSeriesExpansion1}`, lines 110–129) of Aitzhan–Ambrose,
`arXiv:2412.12457v1` (2024-12-16).

## Formalization Notes

None.
-/

public section

open Filter

noncomputable section

namespace Papers.arxiv_2412_12457

namespace QPSobolev

variable {N : ℕ} {s : ℝ}

private def axisVec (j : Fin N) (m : ℤ) : Fin N → ℤ := fun i ↦ if i = j then m else 0

private lemma axisVec_inj (j : Fin N) : Function.Injective (axisVec j) := by
  intro a b h
  have hj := congrFun h j
  simpa [axisVec] using hj

private lemma jpBracket_axisVec (j : Fin N) (m : ℤ) :
    jpBracket (axisVec j m) = jpBracket (![m] : Fin 1 → ℤ) := by
  rw [jpBracket_def, jpBracket_def, latticeNormSq_def, latticeNormSq_def,
    Finset.sum_eq_single j (fun i _ hi ↦ by simp [axisVec, hi]) (by simp),
    Fin.sum_univ_one]
  simp [axisVec]

private lemma mem_range_axisVec_iff (j : Fin N) (k : Fin N → ℤ) :
    k ∈ Set.range (axisVec j) ↔ ∀ i : Fin N, i ≠ j → k i = 0 := by
  constructor
  · rintro ⟨m, rfl⟩ i hi; simp [axisVec, hi]
  · intro hk
    refine ⟨k j, funext fun i ↦ ?_⟩
    by_cases hij : i = j
    · subst hij; simp [axisVec]
    · simp [axisVec, hij, hk i hij]

private def axisEmbedFun (j : Fin N) (g : QPSobolev 1 s) : QPSobolev N s where
  coeff := fun k ↦ if ∀ i : Fin N, i ≠ j → k i = 0 then g.coeff ![k j] else 0
  hermitian := fun k ↦ by
    by_cases hk : ∀ i : Fin N, i ≠ j → k i = 0
    · have hk_neg : ∀ i : Fin N, i ≠ j → (-k) i = 0 := fun i hi ↦ by simp [hk i hi]
      rw [ite_eq_left hk_neg, ite_eq_left hk, Pi.neg_apply,
        show (![-k j] : Fin 1 → ℤ) = -(![k j] : Fin 1 → ℤ) from by ext a; fin_cases a; rfl,
        g.hermitian]
    · have hk_neg : ¬∀ i : Fin N, i ≠ j → (-k) i = 0 := fun h ↦ hk fun i hi ↦ by
        simpa using h i hi
      rw [ite_eq_right hk_neg, ite_eq_right hk, star_zero]
  summable_sq := by
    let F : (Fin N → ℤ) → ℝ := fun k ↦
      jpBracket k ^ (2 * s) *
        ‖if ∀ i : Fin N, i ≠ j → k i = 0 then g.coeff ![k j] else 0‖ ^ 2
    have hF_comp : Summable (F ∘ axisVec j) := by
      let e : (Fin 1 → ℤ) ≃ ℤ :=
        ⟨fun v ↦ v 0, fun m ↦ ![m], fun v ↦ by ext i; fin_cases i; rfl, fun _ ↦ rfl⟩
      refine (e.symm.summable_iff.mpr g.summable_sq).congr fun m ↦ ?_
      have he : e.symm m = ![m] := rfl
      dsimp [F, Function.comp_def]
      rw [jpBracket_axisVec j m, he]
      have hax : ∀ i : Fin N, i ≠ j → axisVec j m i = 0 := fun i hi ↦ by simp [axisVec, hi]
      rw [ite_eq_left hax]
      simp [axisVec]
    refine (Function.Injective.summable_iff (axisVec_inj j) fun k hk ↦ ?_).mp hF_comp
    rw [mem_range_axisVec_iff] at hk
    simp [hk]

@[simp] private lemma axisEmbedFun_coeff (j : Fin N) (g : QPSobolev 1 s) (k : Fin N → ℤ) :
    (axisEmbedFun j g).coeff k =
      if ∀ i : Fin N, i ≠ j → k i = 0 then g.coeff ![k j] else 0 := rfl

/-- Embed a single-frequency periodic Sobolev function `g : QPSobolev 1 s` along coordinate axis
`j : Fin N` inside `QPSobolev N s`, mapping `![m]` to `m • e_j` (`\eqref{FourierSeriesExpansion1}`).
-/
def axisEmbed (j : Fin N) : QPSobolev 1 s →ₗᵢ[ℝ] QPSobolev N s where
  toFun := axisEmbedFun j
  map_add' u v := by ext k; simp only [add_coeff, axisEmbedFun_coeff]; split_ifs <;> simp
  map_smul' c u := by ext k; simp only [smul_coeff, axisEmbedFun_coeff]; split_ifs <;> simp
  norm_map' g := by
    change ‖axisEmbedFun j g‖ = ‖g‖
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg g)).mp ?_
    rw [norm_sq_eq, norm_sq_eq]
    have hts : (∑' k : Fin N → ℤ, jpBracket k ^ (2 * s) * ‖(axisEmbedFun j g).coeff k‖ ^ 2) =
        ∑' m : ℤ, jpBracket (axisVec j m) ^ (2 * s) *
          ‖(axisEmbedFun j g).coeff (axisVec j m)‖ ^ 2 :=
      ((axisVec_inj j).tsum_eq fun k hk ↦ by
        rw [mem_range_axisVec_iff]
        intro i hi
        by_contra hki
        apply hk
        have hnot : ¬∀ i', i' ≠ j → k i' = 0 := fun h ↦ hki (h i hi)
        dsimp only
        simp [axisEmbedFun_coeff, hnot]).symm
    let e : (Fin 1 → ℤ) ≃ ℤ :=
      ⟨fun w ↦ w 0, fun m ↦ ![m], fun w ↦ by ext i; fin_cases i; rfl, fun _ ↦ rfl⟩
    rw [hts, ← e.tsum_eq]
    refine tsum_congr fun w ↦ ?_
    have hax : ∀ i : Fin N, i ≠ j → axisVec j (w 0) i = 0 := fun i hi ↦ by simp [axisVec, hi]
    change jpBracket (axisVec j (w 0)) ^ (2 * s) *
        ‖(axisEmbedFun j g).coeff (axisVec j (w 0))‖ ^ 2 = _
    rw [jpBracket_axisVec, axisEmbedFun_coeff, ite_eq_left hax]
    simp only [axisVec, ite_true]
    exact congrArg (fun u : Fin 1 → ℤ ↦ jpBracket u ^ (2 * s) * ‖g.coeff u‖ ^ 2)
      (by ext a; fin_cases a; rfl)

@[simp] lemma axisEmbed_coeff (j : Fin N) (g : QPSobolev 1 s) (k : Fin N → ℤ) :
    (axisEmbed j g).coeff k = if ∀ i : Fin N, i ≠ j → k i = 0 then g.coeff ![k j] else 0 := by rfl

private lemma finset_sum_coeff_aux {ι : Type*} {r : ℝ} (S : Finset ι) (f : ι → QPSobolev N r)
    (k : Fin N → ℤ) : (∑ i ∈ S, f i).coeff k = ∑ i ∈ S, (f i).coeff k := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih => rw [Finset.sum_insert ha, add_coeff, ih, Finset.sum_insert ha]

/-- Sum of `N` single-frequency periodic functions `f_j` (`\eqref{FourierSeriesExpansion1}`,
`L112`): $\sum_{j=1}^N \mathrm{axisEmbed}\, j\, (f_j) \in H^s_{qp}$. -/
def sumAxisFunctions (f : Fin N → QPSobolev 1 s) : QPSobolev N s :=
  ∑ j : Fin N, axisEmbed j (f j)

lemma sumAxisFunctions_coeff (f : Fin N → QPSobolev 1 s) (k : Fin N → ℤ) :
    (sumAxisFunctions f).coeff k = ∑ j : Fin N, (axisEmbed j (f j)).coeff k := by
  rw [sumAxisFunctions, finset_sum_coeff_aux]

private lemma freqDot_axisVec (α : Fin N → ℝ) (j : Fin N) (m : ℤ) :
    freqDot α (axisVec j m) = freqDot ![α j] (![m] : Fin 1 → ℤ) := by
  rw [freqDot_def, freqDot_def,
    Finset.sum_eq_single j (fun i _ hi ↦ by simp [axisVec, hi]) (by simp),
    Fin.sum_univ_one]
  simp [axisVec]

/-- Pointwise evaluation of a single-axis embedded function equals its 1D periodic evaluation
along frequency `α j`. -/
theorem eval_axisEmbed (j : Fin N) (α : Fin N → ℝ) (g : QPSobolev 1 s) (x : ℝ) :
    (axisEmbed j g).eval α x = g.eval ![α j] x := by
  rw [eval_def, evalComplex_def, eval_def, evalComplex_def]
  have hts : (∑' k : Fin N → ℤ,
      (axisEmbed j g).coeff k * Complex.exp (Complex.I * (freqDot α k : ℂ) * (x : ℂ))) =
      ∑' m : ℤ, (axisEmbed j g).coeff (axisVec j m) *
        Complex.exp (Complex.I * (freqDot α (axisVec j m) : ℂ) * (x : ℂ)) :=
    ((axisVec_inj j).tsum_eq fun k hk ↦ by
      rw [mem_range_axisVec_iff]
      intro i hi
      by_contra hki
      apply hk
      have hnot : ¬∀ i', i' ≠ j → k i' = 0 := fun h ↦ hki (h i hi)
      dsimp only
      simp [axisEmbed_coeff, hnot]).symm
  let e : (Fin 1 → ℤ) ≃ ℤ :=
    ⟨fun w ↦ w 0, fun m ↦ ![m], fun w ↦ by ext i; fin_cases i; rfl, fun _ ↦ rfl⟩
  rw [hts, ← e.tsum_eq]
  congr 1; refine tsum_congr fun w ↦ ?_
  change (axisEmbed j g).coeff (axisVec j (w 0)) *
      Complex.exp (Complex.I * (freqDot α (axisVec j (w 0)) : ℂ) * (x : ℂ)) = _
  rw [axisEmbed_coeff, ite_eq_left (fun i hi ↦ by simp [axisVec, hi]), freqDot_axisVec]
  simp only [axisVec, ite_true]
  exact congrArg (fun u : Fin 1 → ℤ ↦
      g.coeff u * Complex.exp (Complex.I * (freqDot ![α j] u : ℂ) * (x : ℂ)))
    (by ext a; fin_cases a; rfl)

/-- Pointwise evaluation of `sumAxisFunctions f` equals the sum of its 1D components whenever
`s > 1 / 2` (`\eqref{FourierSeriesExpansion1}`). -/
theorem eval_sumAxisFunctions (hs : (1 : ℝ) / 2 < s) (α : Fin N → ℝ)
    (f : Fin N → QPSobolev 1 s) (x : ℝ) :
    (sumAxisFunctions f).eval α x = ∑ j : Fin N, (f j).eval ![α j] x := by
  have hterm : ∀ j : Fin N, Summable (fun k : Fin N → ℤ ↦
      (axisEmbed j (f j)).coeff k * Complex.exp (Complex.I * (freqDot α k : ℂ) * (x : ℂ))) := by
    intro j
    have hg1 : Summable (fun k : Fin N → ℤ ↦ ‖(axisEmbed j (f j)).coeff k‖) := by
      have hg := summable_norm_coeff (N := 1) (by simpa using hs) (f j)
      let e : (Fin 1 → ℤ) ≃ ℤ :=
        ⟨fun w ↦ w 0, fun m ↦ ![m], fun w ↦ by ext i; fin_cases i; rfl, fun _ ↦ rfl⟩
      have hcomp : Summable (fun m : ℤ ↦ ‖(axisEmbed j (f j)).coeff (axisVec j m)‖) := by
        refine (e.symm.summable_iff.mpr hg).congr fun m ↦ ?_
        have he : e.symm m = ![m] := rfl
        rw [axisEmbed_coeff, ite_eq_left (fun i hi ↦ by simp [axisVec, hi])]
        dsimp only [Function.comp_def]
        rw [he]
        simp [axisVec]
      exact (Function.Injective.summable_iff (axisVec_inj j) fun k hk ↦ by
        rw [mem_range_axisVec_iff] at hk
        simp [hk]).mp hcomp
    refine Summable.of_norm_bounded hg1 fun k ↦ ?_
    have hexp : Complex.I * (freqDot α k : ℂ) * (x : ℂ) =
        ((freqDot α k * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [eval_def, evalComplex_def, sumAxisFunctions]
  have hcoeff : ∀ k : Fin N → ℤ, (∑ j : Fin N, axisEmbed j (f j)).coeff k *
      Complex.exp (Complex.I * (freqDot α k : ℂ) * (x : ℂ)) =
      ∑ j : Fin N, (axisEmbed j (f j)).coeff k *
        Complex.exp (Complex.I * (freqDot α k : ℂ) * (x : ℂ)) := fun k ↦ by
    rw [finset_sum_coeff_aux, Finset.sum_mul]
  simp_rw [hcoeff, Summable.tsum_finsetSum (fun j _ ↦ hterm j)]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← evalComplex_def, ← eval_def]
  exact eval_axisEmbed j α (f j) x

private def cosOne1D (s : ℝ) : QPSobolev 1 s :=
  ofFinset {![1], ![-1]} (fun k ↦ if k = ![1] ∨ k = ![-1] then (1 / 2 : ℂ) else 0)
    (fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      exact ite_eq_right_iff.mpr (by tauto))
    (fun k ↦ by
      have hfin : ∀ a : ℤ, k = ![a] ↔ k 0 = a := fun a ↦
        ⟨by rintro rfl; rfl, fun h ↦ by ext i; fin_cases i; exact h⟩
      have hfin_neg : ∀ a : ℤ, -k = ![a] ↔ -k 0 = a := fun a ↦
        ⟨fun h ↦ by simpa using congrFun h 0, fun h ↦ by ext i; fin_cases i; exact h⟩
      simp only [hfin, hfin_neg]
      by_cases h1 : k 0 = 1 ∨ k 0 = -1
      · have h2 : -k 0 = 1 ∨ -k 0 = -1 := by omega
        rw [ite_eq_left h2, ite_eq_left h1]; simp
      · have h2 : ¬(-k 0 = 1 ∨ -k 0 = -1) := by omega
        rw [ite_eq_right h2, ite_eq_right h1]; simp)

@[simp] private lemma cosOne1D_coeff (s : ℝ) (k : Fin 1 → ℤ) :
    (cosOne1D s).coeff k = if k = ![1] ∨ k = ![-1] then (1 / 2 : ℂ) else 0 := by
  rw [cosOne1D, ofFinset_coeff]

/-- Non-closure of `\eqref{FourierSeriesExpansion1}` under multiplication (`L117`): for every
$N \ge 2$ and $s > N / 2$, there exists a sum of axis-periodic functions $u$ whose square $u^2$ in
$H^s_{qp}$ cannot be expressed as any sum of axis-periodic functions. -/
theorem exists_axisSum_mul_not_axisSum {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs : (N : ℝ) / 2 < s) :
    ∃ f : Fin N → QPSobolev 1 s, ∀ g : Fin N → QPSobolev 1 s,
      QPSobolev.algebraMul hs (sumAxisFunctions f) (sumAxisFunctions f) ≠
        sumAxisFunctions g := by
  let j₀ : Fin N := ⟨0, by omega⟩
  let j₁ : Fin N := ⟨1, by omega⟩
  have hj₀₁ : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]
  let f : Fin N → QPSobolev 1 s := fun j ↦ if j = j₀ ∨ j = j₁ then cosOne1D s else 0
  refine ⟨f, fun g heq ↦ ?_⟩
  let k₀ : Fin N → ℤ := axisVec j₀ 1 + axisVec j₁ 1
  have hk₀_0 : k₀ j₀ = 1 := by simp [k₀, axisVec, hj₀₁]
  have hk₀_1 : k₀ j₁ = 1 := by simp [k₀, axisVec, hj₀₁.symm]
  have hRHS : (sumAxisFunctions g).coeff k₀ = 0 := by
    rw [sumAxisFunctions_coeff]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [axisEmbed_coeff, ite_eq_right]
    intro hax
    by_cases hj : j = j₀
    · have : k₀ j₁ = 0 := hax j₁ (hj ▸ hj₀₁.symm)
      omega
    · have : k₀ j₀ = 0 := hax j₀ (Ne.symm hj)
      omega
  have hf_sum : sumAxisFunctions f = axisEmbed j₀ (cosOne1D s) + axisEmbed j₁ (cosOne1D s) := by
    rw [sumAxisFunctions]
    have hsub : ∀ j ∈ (Finset.univ : Finset (Fin N)),
        j ∉ ({j₀, j₁} : Finset (Fin N)) → axisEmbed j (f j) = 0 := fun j _ hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [f, hj.1, hj.2]
    rw [← Finset.sum_subset (Finset.subset_univ {j₀, j₁}) hsub,
      Finset.sum_pair hj₀₁]
    simp [f]
  have hu_coeff : ∀ k : Fin N → ℤ, (sumAxisFunctions f).coeff k =
      if k = axisVec j₀ 1 ∨ k = axisVec j₀ (-1) ∨ k = axisVec j₁ 1 ∨ k = axisVec j₁ (-1)
      then (1 / 2 : ℂ) else 0 := by
    intro k
    rw [hf_sum, add_coeff, axisEmbed_coeff, axisEmbed_coeff]
    have ha : ∀ m : ℤ, k = axisVec j₀ m ↔
        ((∀ i, i ≠ j₀ → k i = 0) ∧ k j₀ = m) := fun m ↦
      ⟨by rintro rfl; exact ⟨fun i hi ↦ by simp [axisVec, hi], by simp [axisVec]⟩,
       fun ⟨h1, h2⟩ ↦ funext fun i ↦ by by_cases hi : i = j₀ <;> simp [axisVec, *]⟩
    have hb : ∀ m : ℤ, k = axisVec j₁ m ↔
        ((∀ i, i ≠ j₁ → k i = 0) ∧ k j₁ = m) := fun m ↦
      ⟨by rintro rfl; exact ⟨fun i hi ↦ by simp [axisVec, hi], by simp [axisVec]⟩,
       fun ⟨h1, h2⟩ ↦ funext fun i ↦ by by_cases hi : i = j₁ <;> simp [axisVec, *]⟩
    by_cases hA : (∀ i, i ≠ j₀ → k i = 0) ∧ (k j₀ = 1 ∨ k j₀ = -1)
    · have hnotB : ¬(∀ i, i ≠ j₁ → k i = 0) := fun hB ↦ by
        have := hB j₀ hj₀₁
        rcases hA.2 with h1 | hm1 <;> omega
      rw [ite_eq_left hA.1, ite_eq_right hnotB]
      have h1 : (![k j₀] : Fin 1 → ℤ) = ![1] ∨ (![k j₀] : Fin 1 → ℤ) = ![-1] := by
        rcases hA.2 with h | h <;> simp [h]
      rw [cosOne1D_coeff, ite_eq_left h1, add_zero, ite_eq_left]
      rcases hA.2 with h | h
      · exact Or.inl ((ha 1).mpr ⟨hA.1, h⟩)
      · exact Or.inr (Or.inl ((ha (-1)).mpr ⟨hA.1, h⟩))
    · by_cases hB : (∀ i, i ≠ j₁ → k i = 0) ∧ (k j₁ = 1 ∨ k j₁ = -1)
      · have hnotA0 : ¬(∀ i, i ≠ j₀ → k i = 0) := fun hA0 ↦ by
          have := hA0 j₁ hj₀₁.symm
          rcases hB.2 with h1 | hm1 <;> omega
        rw [ite_eq_right hnotA0, zero_add, ite_eq_left hB.1]
        have h1 : (![k j₁] : Fin 1 → ℤ) = ![1] ∨ (![k j₁] : Fin 1 → ℤ) = ![-1] := by
          rcases hB.2 with h | h <;> simp [h]
        rw [cosOne1D_coeff, ite_eq_left h1, ite_eq_left]
        rcases hB.2 with h | h
        · exact Or.inr (Or.inr (Or.inl ((hb 1).mpr ⟨hB.1, h⟩)))
        · exact Or.inr (Or.inr (Or.inr ((hb (-1)).mpr ⟨hB.1, h⟩)))
      · have h0A : (if ∀ i, i ≠ j₀ → k i = 0 then (cosOne1D s).coeff ![k j₀] else 0) = 0 := by
          split_ifs with ha0
          · rw [cosOne1D_coeff, ite_eq_right]
            rintro (h | h) <;> apply hA <;> refine ⟨ha0, ?_⟩
            · left; simpa using congrFun h 0
            · right; simpa using congrFun h 0
          · rfl
        have h0B : (if ∀ i, i ≠ j₁ → k i = 0 then (cosOne1D s).coeff ![k j₁] else 0) = 0 := by
          split_ifs with hb0
          · rw [cosOne1D_coeff, ite_eq_right]
            rintro (h | h) <;> apply hB <;> refine ⟨hb0, ?_⟩
            · left; simpa using congrFun h 0
            · right; simpa using congrFun h 0
          · rfl
        rw [h0A, h0B, add_zero, ite_eq_right]
        rintro (h | h | h | h)
        · rw [ha] at h; exact hA ⟨h.1, Or.inl h.2⟩
        · rw [ha] at h; exact hA ⟨h.1, Or.inr h.2⟩
        · rw [hb] at h; exact hB ⟨h.1, Or.inl h.2⟩
        · rw [hb] at h; exact hB ⟨h.1, Or.inr h.2⟩
  let S : Finset (Fin N → ℤ) :=
    {axisVec j₀ 1, axisVec j₀ (-1), axisVec j₁ 1, axisVec j₁ (-1)}
  have hLHS : (algebraMul hs (sumAxisFunctions f) (sumAxisFunctions f)).coeff k₀ = (1 / 2 : ℂ) := by
    rw [algebraMul_coeff]
    have hts : (∑' j : Fin N → ℤ, (sumAxisFunctions f).coeff j *
        (sumAxisFunctions f).coeff (k₀ - j)) =
        ∑ j ∈ S, (sumAxisFunctions f).coeff j * (sumAxisFunctions f).coeff (k₀ - j) := by
      refine tsum_eq_sum fun j hj ↦ ?_
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      rw [hu_coeff j, ite_eq_right (by tauto), zero_mul]
    rw [hts]
    have hd1 : axisVec j₀ 1 ≠ axisVec j₀ (-1) := fun h ↦ by
      have := congrFun h j₀; simp [axisVec] at this
    have hd2 : axisVec j₀ 1 ≠ axisVec j₁ 1 := fun h ↦ by
      have := congrFun h j₀; simp [axisVec, hj₀₁] at this
    have hd3 : axisVec j₀ 1 ≠ axisVec j₁ (-1) := fun h ↦ by
      have := congrFun h j₀; simp [axisVec, hj₀₁] at this
    have hd4 : axisVec j₀ (-1) ≠ axisVec j₁ 1 := fun h ↦ by
      have := congrFun h j₀; simp [axisVec, hj₀₁] at this
    have hd5 : axisVec j₀ (-1) ≠ axisVec j₁ (-1) := fun h ↦ by
      have := congrFun h j₀; simp [axisVec, hj₀₁] at this
    have hd6 : axisVec j₁ 1 ≠ axisVec j₁ (-1) := fun h ↦ by
      have := congrFun h j₁; simp [axisVec] at this
    dsimp only [S]
    rw [Finset.sum_insert (by simp [hd1, hd2, hd3]),
      Finset.sum_insert (by simp [hd4, hd5]), Finset.sum_insert (by simp [hd6]),
      Finset.sum_singleton]
    have hm1 : k₀ - axisVec j₀ 1 = axisVec j₁ 1 := by simp [k₀]
    have hm2 : ¬(k₀ - axisVec j₀ (-1) = axisVec j₀ 1 ∨ k₀ - axisVec j₀ (-1) = axisVec j₀ (-1) ∨
        k₀ - axisVec j₀ (-1) = axisVec j₁ 1 ∨ k₀ - axisVec j₀ (-1) = axisVec j₁ (-1)) := by
      rintro (h | h | h | h) <;>
        have h0 := congrFun h j₀ <;>
        simp [k₀, axisVec, hj₀₁] at h0
    have hm3 : k₀ - axisVec j₁ 1 = axisVec j₀ 1 := by simp [k₀]
    have hm4 : ¬(k₀ - axisVec j₁ (-1) = axisVec j₀ 1 ∨ k₀ - axisVec j₁ (-1) = axisVec j₀ (-1) ∨
        k₀ - axisVec j₁ (-1) = axisVec j₁ 1 ∨ k₀ - axisVec j₁ (-1) = axisVec j₁ (-1)) := by
      rintro (h | h | h | h) <;>
        have h1 := congrFun h j₁ <;>
        simp [k₀, axisVec, hj₀₁.symm] at h1
    rw [hu_coeff (axisVec j₀ 1), hu_coeff (axisVec j₀ (-1)), hu_coeff (axisVec j₁ 1),
      hu_coeff (axisVec j₁ (-1)), hu_coeff (k₀ - axisVec j₀ 1), hu_coeff (k₀ - axisVec j₀ (-1)),
      hu_coeff (k₀ - axisVec j₁ 1), hu_coeff (k₀ - axisVec j₁ (-1)), hm1, hm3,
      ite_eq_right hm2, ite_eq_right hm4]
    norm_num
  have h0 := congrArg (fun u : QPSobolev N s ↦ u.coeff k₀) heq
  rw [hLHS, hRHS] at h0
  norm_num at h0

private lemma hasAveragedIntegralC_eval_mul_exp {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s)
    {α : Fin N → ℝ} (hα : IsNonresonant α) (w : QPSobolev N s) (k₀ : Fin N → ℤ) :
    HasAveragedIntegralC (fun x : ℝ ↦
      (w.eval α x : ℂ) * Complex.exp (-Complex.I * (freqDot α k₀ : ℂ) * (x : ℂ)))
      (w.coeff k₀) := by
  let c : (Fin N → ℤ) → ℂ := fun m ↦ w.coeff (m + k₀)
  have hc : Summable (fun m : Fin N → ℤ ↦ ‖c m‖) :=
    (Equiv.addRight k₀).summable_iff.mpr (summable_norm_coeff hs w)
  have havg := hasAveragedIntegralC_tsum_exp (freqDot_zero α) ((isNonresonant_iff α).mp hα) hc
  have havg' : HasAveragedIntegralC (fun x : ℝ ↦
      (w.eval α x : ℂ) * Complex.exp (-Complex.I * (freqDot α k₀ : ℂ) * (x : ℂ))) (c 0) := by
    refine havg.congr fun x ↦ ?_
    rw [← evalComplex_eq_ofReal α w x (summable_norm_coeff hs w), evalComplex_def,
      ← tsum_mul_right]
    conv_rhs => rw [← (Equiv.addRight k₀).tsum_eq]
    refine tsum_congr fun m ↦ ?_
    change w.coeff (m + k₀) * Complex.exp (Complex.I * (freqDot α m : ℂ) * (x : ℂ)) =
      w.coeff (m + k₀) * Complex.exp (Complex.I * (freqDot α (m + k₀) : ℂ) * (x : ℂ)) *
        Complex.exp (-Complex.I * (freqDot α k₀ : ℂ) * (x : ℂ))
    conv_rhs => rw [mul_assoc, ← Complex.exp_add]
    congr 2
    have hdot : freqDot α (m + k₀) - freqDot α k₀ = freqDot α m := by
      rw [freqDot_add, add_sub_cancel_right]
    rw [← hdot]
    push_cast
    ring
  simpa [c] using havg'

/-- Pointwise evaluation refutation of `\eqref{FourierSeriesExpansion1}` (`L117`): for any
$s > 1$ and $\alpha = (1, \sqrt{2})$, the square of $\cos x + \cos(\sqrt{2} x)$ cannot be
written pointwise on $\mathbb{R}$ as a sum of single-axis periodic functions $g_1 + g_2$. -/
theorem exists_axisSum_eval_sq_not_axisSum_eval {s : ℝ} (hs : (1 : ℝ) < s) :
    ∀ g : Fin 2 → QPSobolev 1 s, ∃ x : ℝ,
      ((cosOnePlusCosSqrtTwo s).eval sqrtTwoFreq x) ^ 2 ≠
        (sumAxisFunctions g).eval sqrtTwoFreq x := by
  intro g
  by_contra h
  push Not at h
  have hs2 : (2 : ℝ) / 2 < s := by norm_num; exact hs
  let u2 : QPSobolev 2 s :=
    algebraMul hs2 (cosOnePlusCosSqrtTwo s) (cosOnePlusCosSqrtTwo s)
  let k₀ : Fin 2 → ℤ := ![1, 1]
  have hLHS := hasAveragedIntegralC_eval_mul_exp hs2 isNonresonant_sqrtTwoFreq u2 k₀
  have hRHS := hasAveragedIntegralC_eval_mul_exp hs2 isNonresonant_sqrtTwoFreq
    (sumAxisFunctions g) k₀
  have hfg : (fun x : ℝ ↦ (u2.eval sqrtTwoFreq x : ℂ) *
      Complex.exp (-Complex.I * (freqDot sqrtTwoFreq k₀ : ℂ) * (x : ℂ))) =
      fun x : ℝ ↦ ((sumAxisFunctions g).eval sqrtTwoFreq x : ℂ) *
        Complex.exp (-Complex.I * (freqDot sqrtTwoFreq k₀ : ℂ) * (x : ℂ)) := by
    ext x
    dsimp only [u2]
    rw [eval_algebraMul, ← sq, h x]
  rw [hfg] at hLHS
  have heq : u2.coeff k₀ = (sumAxisFunctions g).coeff k₀ := hLHS.unique hRHS
  have hk_RHS : (sumAxisFunctions g).coeff k₀ = 0 := by
    rw [sumAxisFunctions_coeff, Fin.sum_univ_two, axisEmbed_coeff, axisEmbed_coeff]
    have h0 : ¬∀ i : Fin 2, i ≠ 0 → k₀ i = 0 := fun f ↦ by
      have := f 1 (by decide)
      simp [k₀] at this
    have h1 : ¬∀ i : Fin 2, i ≠ 1 → k₀ i = 0 := fun f ↦ by
      have := f 0 (by decide)
      simp [k₀] at this
    rw [ite_eq_right h0, ite_eq_right h1, add_zero]
  have hk_LHS : u2.coeff k₀ = 1 / 2 := by
    dsimp only [u2]
    rw [algebraMul_coeff]
    let S2 : Finset (Fin 2 → ℤ) := {![1, 0], ![-1, 0], ![0, 1], ![0, -1]}
    have hts : (∑' j : Fin 2 → ℤ, (cosOnePlusCosSqrtTwo s).coeff j *
        (cosOnePlusCosSqrtTwo s).coeff (k₀ - j)) =
        ∑ j ∈ S2,
          (cosOnePlusCosSqrtTwo s).coeff j * (cosOnePlusCosSqrtTwo s).coeff (k₀ - j) := by
      refine tsum_eq_sum fun j hj ↦ ?_
      rw [cosOnePlusCosSqrtTwo_coeff, ite_eq_right]
      · exact zero_mul _
      · intro hc
        apply hj
        simp only [S2, Finset.mem_insert, Finset.mem_singleton]
        rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (by ext i; fin_cases i <;> simpa using ‹_›)
        · exact Or.inr (Or.inl (by ext i; fin_cases i <;> simpa using ‹_›))
        · exact Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simpa using ‹_›)))
        · exact Or.inr (Or.inr (Or.inr (by ext i; fin_cases i <;> simpa using ‹_›)))
    have hne : ∀ a b c d : ℤ, (a ≠ c ∨ b ≠ d) → (![a, b] : Fin 2 → ℤ) ≠ ![c, d] := by
      rintro a b c d (h | h) heq
      · exact h (by simpa using congrFun heq 0)
      · exact h (by simpa using congrFun heq 1)
    rw [hts]
    dsimp only [S2]
    rw [Finset.sum_insert (by simp [hne 1 0 (-1) 0, hne 1 0 0 1, hne 1 0 0 (-1)]),
      Finset.sum_insert (by simp [hne (-1) 0 0 1, hne (-1) 0 0 (-1)]),
      Finset.sum_insert (by simp [hne 0 1 0 (-1)]), Finset.sum_singleton]
    simp [k₀]
    norm_num
  rw [hk_LHS, hk_RHS] at heq
  norm_num at heq

end QPSobolev

end Papers.arxiv_2412_12457

end
