module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claude-Alain Faure, "Elementary real
   analysis without compactness argument", arXiv:2410.19376 (v2),
   https://arxiv.org/abs/2410.19376v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_19376.KeyLemmas
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Semicontinuity.Defs
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Theorems 1–4, Dini Derivative Corollaries, and Heine's Theorem (`arXiv:2410.19376v2`)

This module formalizes Theorems 1–4, Corollaries 1–2 (monotonicity from Dini derivatives),
and Heine's uniform continuity theorem from Claude-Alain Faure, *Elementary real analysis
without compactness argument* (`arXiv:2410.19376v2`), proved directly via the First and Second
key-lemmas without compactness arguments.

## Main declarations

* `Papers.arxiv_2410_19376.theorem_1`: Locally bounded functions on `[a, b]` are bounded.
* `Papers.arxiv_2410_19376.theorem_2`: Zero-free continuous functions on `[a, b]` have constant
  sign.
* `Papers.arxiv_2410_19376.theorem_3`: Upper semicontinuous functions on a nonempty closed
  subset `C ⊆ [a, b]` attain a maximum.
* `Papers.arxiv_2410_19376.theorem_4`: Strict monotonicity on `[c, d]` from left local
  increase and right upward reachability.
* `Papers.arxiv_2410_19376.lowerLeftDiniDeriv`: Lower left Dini derivative
  `\underline{D}_- f(s)`.
* `Papers.arxiv_2410_19376.upperRightDiniDeriv`: Upper right Dini derivative
  `\overline{D}_+ f(s)`.
* `Papers.arxiv_2410_19376.corollary_1`: Strict monotonicity on `[c, d]` when
  `\underline{D}_- f(s) > 0` on `(c, d]` and `\overline{D}_+ f(s) > 0` on `[c, d)`.
* `Papers.arxiv_2410_19376.corollary_2`: Monotonicity on `[c, d]` when
  `\underline{D}_- f(s) ≥ 0` on `(c, d]` and `\overline{D}_+ f(s) ≥ 0` on `[c, d)`.
* `Papers.arxiv_2410_19376.heine_theorem`: Heine's theorem (continuous functions on a closed
  subset `C ⊆ [a, b]` are uniformly continuous).

## Source correspondence

* Theorem 1 (`main.tex`, lines 132–147): `theorem_1`.
* Theorem 2 (`main.tex`, lines 153–170): `theorem_2`.
* Theorem 3 (`main.tex`, lines 176–200): `theorem_3`.
* Theorem 4 (`main.tex`, lines 206–233): `theorem_4`.
* Corollary 1 (`main.tex`, lines 240–257): `corollary_1`.
* Corollary 2 (`main.tex`, lines 263–278): `corollary_2`.
* Heine's theorem (`main.tex`, lines 284–308): `heine_theorem`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_19376

/-- **Theorem 1** (`arXiv:2410.19376v2`, lines 132–147). If `f : ℝ → ℝ` is locally bounded on
`[a, b]` (`a ≤ b`), then `f` is bounded on `[a, b]`. -/
theorem theorem_1 {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ∀ s ∈ Set.Icc a b, ∃ δ > 0,
      Bornology.IsBounded (f '' (Set.Icc a b ∩ Set.Icc (s - δ) (s + δ)))) :
    Bornology.IsBounded (f '' Set.Icc a b) := by
  refine second_key_lemma hab {I | Bornology.IsBounded (f '' I)} (fun r s t _ hrs hst _ h1 h2 ↦ ?_)
    hf
  have hsub : Set.Icc a t ⊆ Set.Icc a s ∪ Set.Icc r t := by
    intro x hx
    rcases le_or_gt x s with hxs | hsx
    · exact Or.inl ⟨hx.1, hxs⟩
    · exact Or.inr ⟨le_of_lt (lt_trans hrs hsx), hx.2⟩
  exact (h1.union h2).subset (Set.image_union f _ _ ▸ Set.image_mono hsub)

/-- **Theorem 2** (`arXiv:2410.19376v2`, lines 153–170). Any zero-free continuous function
`f` on `[a, b]` (`a ≤ b`) has constant sign on `[a, b]`. -/
theorem theorem_2 {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hne : ∀ x ∈ Set.Icc a b, f x ≠ 0) :
    (∀ x ∈ Set.Icc a b, 0 < f x) ∨ (∀ x ∈ Set.Icc a b, f x < 0) := by
  let ℐ : Set (Set ℝ) := {I | (∀ x ∈ I, 0 < f x) ∨ (∀ x ∈ I, f x < 0)}
  refine second_key_lemma hab ℐ (fun r s t har hrs hst htb h1 h2 ↦ ?_) (fun s hs ↦ ?_)
  · have hs_as : s ∈ Set.Icc a s := ⟨le_trans har (le_of_lt hrs), le_rfl⟩
    have hs_rt : s ∈ Set.Icc r t := ⟨le_of_lt hrs, hst⟩
    have hsub : Set.Icc a t ⊆ Set.Icc a s ∪ Set.Icc r t := by
      intro x hx
      rcases le_or_gt x s with hxs | hsx
      · exact Or.inl ⟨hx.1, hxs⟩
      · exact Or.inr ⟨le_of_lt (lt_trans hrs hsx), hx.2⟩
    rcases h1 with h1pos | h1neg <;> rcases h2 with h2pos | h2neg
    · refine Or.inl fun x hx ↦ ?_
      rcases hsub hx with hx1 | hx2
      · exact h1pos x hx1
      · exact h2pos x hx2
    · exact (lt_asymm (h1pos s hs_as) (h2neg s hs_rt)).elim
    · exact (lt_asymm (h2pos s hs_rt) (h1neg s hs_as)).elim
    · refine Or.inr fun x hx ↦ ?_
      rcases hsub hx with hx1 | hx2
      · exact h1neg x hx1
      · exact h2neg x hx2
  · rcases lt_or_gt_of_ne (hne s hs) with hneg | hpos
    · have hev : ∀ᶠ x in nhdsWithin s (Set.Icc a b), f x < 0 :=
        (hf s hs).eventually (Iio_mem_nhds hneg)
      obtain ⟨δ, hδ, hball⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp hev
      refine ⟨δ / 2, half_pos hδ, Or.inr fun x hx ↦ hball ⟨?_, hx.1⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
    · have hev : ∀ᶠ x in nhdsWithin s (Set.Icc a b), 0 < f x :=
        (hf s hs).eventually (Ioi_mem_nhds hpos)
      obtain ⟨δ, hδ, hball⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp hev
      refine ⟨δ / 2, half_pos hδ, Or.inl fun x hx ↦ hball ⟨?_, hx.1⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩

/-- **Theorem 3** (`arXiv:2410.19376v2`, lines 176–200). Any upper semicontinuous function `f`
defined on a nonempty closed subset `C ⊆ [a, b]` attains a maximum on `C`. -/
theorem theorem_3 {a b : ℝ} {C : Set ℝ} (hC_sub : C ⊆ Set.Icc a b)
    (hC_closed : IsClosed C) (hC_ne : C.Nonempty) {f : ℝ → ℝ}
    (hf : UpperSemicontinuousOn f C) :
    ∃ y ∈ C, ∀ x ∈ C, f x ≤ f y := by
  by_contra hno
  push Not at hno
  obtain ⟨x₀, hx₀⟩ := hC_ne
  have hab : a ≤ b := le_trans (hC_sub hx₀).1 (hC_sub hx₀).2
  let ℐ : Set (Set ℝ) := {I | ∃ y ∈ C, ∀ x ∈ I ∩ C, f x < f y}
  have h_all : Set.Icc a b ∈ ℐ := by
    refine second_key_lemma hab ℐ (fun r s t _ hrs _ _ h1 h2 ↦ ?_) (fun s _ ↦ ?_)
    · obtain ⟨y₁, hy₁C, hy₁⟩ := h1
      obtain ⟨y₂, hy₂C, hy₂⟩ := h2
      by_cases h12 : f y₁ ≤ f y₂
      · refine ⟨y₂, hy₂C, fun x hx ↦ ?_⟩
        rcases le_or_gt x s with hxs | hsx
        · exact lt_of_lt_of_le (hy₁ x ⟨⟨hx.1.1, hxs⟩, hx.2⟩) h12
        · exact hy₂ x ⟨⟨le_of_lt (lt_trans hrs hsx), hx.1.2⟩, hx.2⟩
      · push Not at h12
        refine ⟨y₁, hy₁C, fun x hx ↦ ?_⟩
        rcases le_or_gt x s with hxs | hsx
        · exact hy₁ x ⟨⟨hx.1.1, hxs⟩, hx.2⟩
        · exact lt_trans (hy₂ x ⟨⟨le_of_lt (lt_trans hrs hsx), hx.1.2⟩, hx.2⟩) h12
    · by_cases hsC : s ∈ C
      · obtain ⟨y, hyC, hsy⟩ := hno s hsC
        obtain ⟨δ, hδ, hball⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp (hf s hsC (f y) hsy)
        refine ⟨δ / 2, half_pos hδ, y, hyC, fun x hx ↦ hball ⟨?_, hx.2⟩⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hx.1.2.1], by linarith [hx.1.2.2]⟩
      · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hC_closed.isOpen_compl s hsC
        refine ⟨δ / 2, half_pos hδ, x₀, hx₀, fun x hx ↦ ?_⟩
        exfalso
        refine hball ?_ hx.2
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hx.1.2.1], by linarith [hx.1.2.2]⟩
  obtain ⟨y, hyC, hy⟩ := h_all
  have hy_mem : y ∈ Set.Icc a b ∩ C := ⟨hC_sub hyC, hyC⟩
  exact lt_irrefl (f y) (hy y hy_mem)

/-- **Theorem 4** (`arXiv:2410.19376v2`, lines 206–233). Let `f : ℝ → ℝ` satisfy:
1. for every `s ∈ (c, d]`, there exists `r ∈ [c, s)` such that `f x < f s` for all `x ∈ [r, s)`;
2. for all `s ∈ [c, d)` and `t ∈ (s, d]`, there exists `x ∈ (s, t]` with `f s < f x`.

Then `f` is strictly increasing on `[c, d]`. -/
theorem theorem_4 {c d : ℝ} {f : ℝ → ℝ}
    (h1 : ∀ s ∈ Set.Ioc c d, ∃ r ∈ Set.Ico c s, ∀ x ∈ Set.Ico r s, f x < f s)
    (h2 : ∀ s ∈ Set.Ico c d, ∀ t ∈ Set.Ioc s d, ∃ x ∈ Set.Ioc s t, f s < f x) :
    StrictMonoOn f (Set.Icc c d) := by
  intro a ha b hb hab
  let ℐ : Set (Set ℝ) := {I | f (sInf I) < f (sSup I)}
  have h_ab : Set.Icc a b ∈ ℐ := by
    refine first_key_lemma hab ℐ (fun s t has hst _ h1I h2I ↦ ?_) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · change f (sInf (Set.Icc a t)) < f (sSup (Set.Icc a t))
      change f (sInf (Set.Icc a s)) < f (sSup (Set.Icc a s)) at h1I
      change f (sInf (Set.Icc s t)) < f (sSup (Set.Icc s t)) at h2I
      rw [csInf_Icc (le_of_lt (lt_trans has hst)), csSup_Icc (le_of_lt (lt_trans has hst))]
      rw [csInf_Icc (le_of_lt has), csSup_Icc (le_of_lt has)] at h1I
      rw [csInf_Icc (le_of_lt hst), csSup_Icc (le_of_lt hst)] at h2I
      exact lt_trans h1I h2I
    · obtain ⟨r, ⟨hcr, hrs⟩, hr_lt⟩ := h1 s ⟨lt_of_le_of_lt ha.1 hs.1, le_trans hs.2 hb.2⟩
      refine ⟨max a r, ⟨le_max_left a r, max_lt hs.1 hrs⟩, fun x hx ↦ ?_⟩
      change f (sInf (Set.Icc x s)) < f (sSup (Set.Icc x s))
      rw [csInf_Icc (le_of_lt hx.2), csSup_Icc (le_of_lt hx.2)]
      exact hr_lt x ⟨le_trans (le_max_right a r) hx.1, hx.2⟩
    · obtain ⟨x, hx, hfx⟩ := h2 s ⟨le_trans ha.1 hs.1, lt_of_lt_of_le hs.2 hb.2⟩
        b ⟨hs.2, hb.2⟩
      refine ⟨x, hx, ?_⟩
      change f (sInf (Set.Icc s x)) < f (sSup (Set.Icc s x))
      rw [csInf_Icc (le_of_lt hx.1), csSup_Icc (le_of_lt hx.1)]
      exact hfx
  change f (sInf (Set.Icc a b)) < f (sSup (Set.Icc a b)) at h_ab
  rwa [csInf_Icc (le_of_lt hab), csSup_Icc (le_of_lt hab)] at h_ab

/-- Lower left Dini derivative `\underline{D}_- f(s) = \sup_{r < s} \inf_{r ≤ x < s}
\frac{f(s) - f(x)}{s - x}` in `EReal` (`arXiv:2410.19376v2`, line 251). -/
@[expose] noncomputable def lowerLeftDiniDeriv (f : ℝ → ℝ) (s : ℝ) : EReal :=
  ⨆ (r : ℝ) (_ : r < s), ⨅ (x ∈ Set.Ico r s), (((f s - f x) / (s - x) : ℝ) : EReal)

/-- Upper right Dini derivative `\overline{D}_+ f(s) = \inf_{s < t} \sup_{s < x ≤ t}
\frac{f(x) - f(s)}{x - s}` in `EReal` (`arXiv:2410.19376v2`, line 255). -/
@[expose] noncomputable def upperRightDiniDeriv (f : ℝ → ℝ) (s : ℝ) : EReal :=
  ⨅ (t : ℝ) (_ : s < t), ⨆ (x ∈ Set.Ioc s t), (((f x - f s) / (x - s) : ℝ) : EReal)

theorem lowerLeftDiniDeriv_def (f : ℝ → ℝ) (s : ℝ) :
    lowerLeftDiniDeriv f s =
      ⨆ (r : ℝ) (_ : r < s), ⨅ (x ∈ Set.Ico r s), (((f s - f x) / (s - x) : ℝ) : EReal) :=
  rfl

theorem upperRightDiniDeriv_def (f : ℝ → ℝ) (s : ℝ) :
    upperRightDiniDeriv f s =
      ⨅ (t : ℝ) (_ : s < t), ⨆ (x ∈ Set.Ioc s t), (((f x - f s) / (x - s) : ℝ) : EReal) :=
  rfl

private lemma exists_lt_of_gt_lowerLeftDiniDeriv {f : ℝ → ℝ} {s μ : ℝ}
    (h : (μ : EReal) < lowerLeftDiniDeriv f s) :
    ∃ r < s, ∀ x ∈ Set.Ico r s, μ < (f s - f x) / (s - x) := by
  rw [lowerLeftDiniDeriv_def, lt_iSup_iff] at h
  obtain ⟨r, hr⟩ := h
  rw [lt_iSup_iff] at hr
  obtain ⟨hrs, hr_inf⟩ := hr
  refine ⟨r, hrs, fun x hx ↦ ?_⟩
  have hle : (⨅ y ∈ Set.Ico r s, (((f s - f y) / (s - y) : ℝ) : EReal)) ≤
      (((f s - f x) / (s - x) : ℝ) : EReal) :=
    iInf₂_le x hx
  exact EReal.coe_lt_coe_iff.mp (lt_of_lt_of_le hr_inf hle)

private lemma exists_lt_of_gt_upperRightDiniDeriv {f : ℝ → ℝ} {s t μ : ℝ} (hst : s < t)
    (h : (μ : EReal) < upperRightDiniDeriv f s) :
    ∃ x ∈ Set.Ioc s t, μ < (f x - f s) / (x - s) := by
  rw [upperRightDiniDeriv_def] at h
  have hle : (⨅ (u : ℝ) (_ : s < u),
      ⨆ (x ∈ Set.Ioc s u), (((f x - f s) / (x - s) : ℝ) : EReal)) ≤
      ⨆ (x ∈ Set.Ioc s t), (((f x - f s) / (x - s) : ℝ) : EReal) :=
    iInf₂_le t hst
  have hsup : (μ : EReal) < ⨆ (x ∈ Set.Ioc s t), (((f x - f s) / (x - s) : ℝ) : EReal) :=
    lt_of_lt_of_le h hle
  rw [lt_iSup_iff] at hsup
  obtain ⟨x, hx⟩ := hsup
  rw [lt_iSup_iff] at hx
  obtain ⟨hx_mem, hx_gt⟩ := hx
  exact ⟨x, hx_mem, EReal.coe_lt_coe_iff.mp hx_gt⟩

/-- **Corollary 1** (`arXiv:2410.19376v2`, lines 240–257). If `f : ℝ → ℝ` satisfies
`\underline{D}_- f(s) > 0` for all `s ∈ (c, d]` and `\overline{D}_+ f(s) > 0` for all
`s ∈ [c, d)`, then `f` is strictly increasing on `[c, d]`. -/
theorem corollary_1 {c d : ℝ} {f : ℝ → ℝ}
    (h1 : ∀ s ∈ Set.Ioc c d, (0 : EReal) < lowerLeftDiniDeriv f s)
    (h2 : ∀ s ∈ Set.Ico c d, (0 : EReal) < upperRightDiniDeriv f s) :
    StrictMonoOn f (Set.Icc c d) := by
  refine theorem_4 (fun s hs ↦ ?_) (fun s hs t ht ↦ ?_)
  · have h0 : ((0 : ℝ) : EReal) < lowerLeftDiniDeriv f s := h1 s hs
    obtain ⟨r, hrs, hr_pos⟩ := exists_lt_of_gt_lowerLeftDiniDeriv h0
    refine ⟨max c r, ⟨le_max_left c r, max_lt hs.1 hrs⟩, fun x hx ↦ ?_⟩
    have hq : 0 < (f s - f x) / (s - x) := hr_pos x ⟨le_trans (le_max_right c r) hx.1, hx.2⟩
    have hsx : 0 < s - x := sub_pos.mpr hx.2
    have hdiff : 0 < f s - f x := (div_pos_iff_of_pos_right hsx).mp hq
    exact sub_pos.mp hdiff
  · have h0 : ((0 : ℝ) : EReal) < upperRightDiniDeriv f s := h2 s hs
    obtain ⟨x, hx, hq⟩ := exists_lt_of_gt_upperRightDiniDeriv ht.1 h0
    refine ⟨x, hx, ?_⟩
    have hxs : 0 < x - s := sub_pos.mpr hx.1
    have hdiff : 0 < f x - f s := (div_pos_iff_of_pos_right hxs).mp hq
    exact sub_pos.mp hdiff

/-- **Corollary 2** (`arXiv:2410.19376v2`, lines 263–278). If `f : ℝ → ℝ` satisfies
`\underline{D}_- f(s) ≥ 0` for all `s ∈ (c, d]` and `\overline{D}_+ f(s) ≥ 0` for all
`s ∈ [c, d)`, then `f` is increasing (`MonotoneOn`) on `[c, d]`. -/
theorem corollary_2 {c d : ℝ} {f : ℝ → ℝ}
    (h1 : ∀ s ∈ Set.Ioc c d, (0 : EReal) ≤ lowerLeftDiniDeriv f s)
    (h2 : ∀ s ∈ Set.Ico c d, (0 : EReal) ≤ upperRightDiniDeriv f s) :
    MonotoneOn f (Set.Icc c d) := by
  intro a ha b hb hab_le
  rcases eq_or_lt_of_le hab_le with rfl | hab
  · exact le_rfl
  · by_contra hnot
    push Not at hnot
    let m : ℝ := (f b - f a) / (b - a)
    have hm_neg : m < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hnot) (sub_pos.mpr hab)
    let ε : ℝ := (-m) / 2
    have hε : 0 < ε := half_pos (neg_pos.mpr hm_neg)
    let g : ℝ → ℝ := fun x ↦ f x - m * (x - a)
    have hg_strict : StrictMonoOn g (Set.Icc c d) := by
      refine corollary_1 (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · have hneg_lt : ((-ε : ℝ) : EReal) < lowerLeftDiniDeriv f s :=
          lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (neg_lt_zero.mpr hε)) (h1 s hs)
        obtain ⟨r, hrs, hr_gt⟩ := exists_lt_of_gt_lowerLeftDiniDeriv hneg_lt
        rw [lowerLeftDiniDeriv_def]
        refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hε) ?_
        refine le_iSup_of_le r (le_iSup_of_le hrs (le_iInf₂ fun x hx ↦ ?_))
        refine EReal.coe_le_coe_iff.mpr ?_
        have hxs : s - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt hx.2)
        have hq_eq : (g s - g x) / (s - x) = (f s - f x) / (s - x) - m := by
          dsimp only [g]
          have hnum : f s - m * (s - a) - (f x - m * (x - a)) =
              (f s - f x) - m * (s - x) := by ring
          rw [hnum, sub_div, mul_div_cancel_right₀ _ hxs]
        rw [hq_eq]
        have hxq := hr_gt x hx
        dsimp only [ε] at hxq ⊢
        linarith
      · rw [upperRightDiniDeriv_def]
        refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hε) ?_
        refine le_iInf₂ fun t hst ↦ ?_
        have hneg_lt : ((-ε : ℝ) : EReal) < upperRightDiniDeriv f s :=
          lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (neg_lt_zero.mpr hε)) (h2 s hs)
        obtain ⟨x, hx, hxq⟩ := exists_lt_of_gt_upperRightDiniDeriv hst hneg_lt
        refine le_iSup₂_of_le x hx (EReal.coe_le_coe_iff.mpr ?_)
        have hxs : x - s ≠ 0 := sub_ne_zero.mpr (ne_of_gt hx.1)
        have hq_eq : (g x - g s) / (x - s) = (f x - f s) / (x - s) - m := by
          dsimp only [g]
          have hnum : f x - m * (x - a) - (f s - m * (s - a)) =
              (f x - f s) - m * (x - s) := by ring
          rw [hnum, sub_div, mul_div_cancel_right₀ _ hxs]
        rw [hq_eq]
        dsimp only [ε] at hxq ⊢
        linarith
    have hgab : g a < g b := hg_strict ha hb hab
    have hgab_eq : g a = g b := by
      dsimp only [g, m]
      have hba : b - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hab)
      rw [sub_self, mul_zero, sub_zero, div_mul_cancel₀ _ hba, sub_sub_cancel]
    exact lt_irrefl (g a) (hgab_eq ▸ hgab)

/-- **Heine's theorem** (`arXiv:2410.19376v2`, lines 284–308). Every continuous function `f` on a
closed subset `C ⊆ [a, b]` is uniformly continuous on `C`. -/
theorem heine_theorem {a b : ℝ} {C : Set ℝ} (hC_sub : C ⊆ Set.Icc a b)
    (hC_closed : IsClosed C) {f : ℝ → ℝ} (hf : ContinuousOn f C) :
    UniformContinuousOn f C := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  rcases C.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨1, zero_lt_one, by simp⟩
  · have hab : a ≤ b := le_trans (hC_sub hx₀).1 (hC_sub hx₀).2
    let ℐ : Set (Set ℝ) :=
      {I | ∃ δ > 0, ∀ x ∈ I ∩ C, ∀ y ∈ I ∩ C, dist x y < δ → dist (f x) (f y) < ε}
    have h_all : Set.Icc a b ∈ ℐ := by
      refine second_key_lemma hab ℐ (fun r s t har hrs _ _ h1 h2 ↦ ?_) (fun s _ ↦ ?_)
      · obtain ⟨δ₁, hδ₁, hI₁⟩ := h1
        obtain ⟨δ₂, hδ₂, hI₂⟩ := h2
        refine ⟨min (min δ₁ δ₂) (s - r), lt_min (lt_min hδ₁ hδ₂) (sub_pos.mpr hrs),
          fun x hx y hy hxy ↦ ?_⟩
        have hxy_abs : -(s - r) < x - y ∧ x - y < s - r := by
          rw [← abs_lt, ← Real.dist_eq]
          exact lt_of_lt_of_le hxy (min_le_right _ _)
        rcases le_or_gt x s with hxs | hsx
        · rcases le_or_gt y s with hys | hsy
          · exact hI₁ x ⟨⟨hx.1.1, hxs⟩, hx.2⟩ y ⟨⟨hy.1.1, hys⟩, hy.2⟩
              (lt_of_lt_of_le hxy (le_trans (min_le_left _ _) (min_le_left _ _)))
          · exact hI₂ x ⟨⟨by linarith, hx.1.2⟩, hx.2⟩
              y ⟨⟨le_of_lt (lt_trans hrs hsy), hy.1.2⟩, hy.2⟩
              (lt_of_lt_of_le hxy (le_trans (min_le_left _ _) (min_le_right _ _)))
        · exact hI₂ x ⟨⟨le_of_lt (lt_trans hrs hsx), hx.1.2⟩, hx.2⟩
            y ⟨⟨by linarith [hx.1.1], hy.1.2⟩, hy.2⟩
            (lt_of_lt_of_le hxy (le_trans (min_le_left _ _) (min_le_right _ _)))
      · by_cases hsC : s ∈ C
        · obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hf s hsC) (ε / 2) (half_pos hε)
          refine ⟨δ / 2, half_pos hδ, δ / 2, half_pos hδ, fun x hx y hy _ ↦ ?_⟩
          have hxs : dist x s < δ := by
            rw [Real.dist_eq, abs_lt]
            exact ⟨by linarith [hx.1.2.1], by linarith [hx.1.2.2]⟩
          have hys : dist y s < δ := by
            rw [Real.dist_eq, abs_lt]
            exact ⟨by linarith [hy.1.2.1], by linarith [hy.1.2.2]⟩
          calc dist (f x) (f y) ≤ dist (f x) (f s) + dist (f s) (f y) := dist_triangle _ _ _
            _ = dist (f x) (f s) + dist (f y) (f s) := by rw [dist_comm (f s) (f y)]
            _ < ε / 2 + ε / 2 := add_lt_add (hball hx.2 hxs) (hball hy.2 hys)
            _ = ε := add_halves ε
        · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hC_closed.isOpen_compl s hsC
          refine ⟨δ / 2, half_pos hδ, 1, zero_lt_one, fun x hx _ _ _ ↦ ?_⟩
          exfalso
          refine hball ?_ hx.2
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hx.1.2.1], by linarith [hx.1.2.2]⟩
    obtain ⟨δ, hδ, hI⟩ := h_all
    refine ⟨δ, hδ, fun x hx y hy hxy ↦ ?_⟩
    exact hI x ⟨hC_sub hx, hx⟩ y ⟨hC_sub hy, hy⟩ hxy

end Papers.arxiv_2410_19376
