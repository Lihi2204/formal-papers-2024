module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théodore Cherrière, "Towards topology
   optimization of a hybrid-excited machine using recursive material interpolation",
   arXiv:2404.18625, https://arxiv.org/abs/2404.18625. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_18625.RecursiveInterp

/-!
# Hybrid-Excited Rotor Objective, Hybridization Indicator, and 16-Material Domains

This module formalizes Section 3 (`Cherriere_SCEE24.tex`, lines 190–271) of Théodore Cherrière's
preprint (`arXiv:2404.18625`) on topology optimization of a hybrid-excited electric machine rotor:

1. **Hybrid-excited flux optimization objective $J_\gamma$ (Eq. (4))**:
   `hybridFluxObjective`, its convex-combination reformulation for $\gamma \in [-1, 1]$, exact
   boundary and midpoint specializations ($\gamma = 1$ maximizing $\phi^+$, $\gamma = -1$
   maximizing $\phi^-$, $\gamma = 0$ maximizing the balanced combination $(\phi^+ + \phi^-)/2$),
   monotonicity, and chain-rule design sensitivity via `drhoK`.
2. **Hybridization indicator $sd_0$ (Section 3.2, lines 243–244)**:
   the equal-magnitude diagonal cross `equalMagnitudeLocus`, Euclidean distance identity
   `min_abs_sub_abs_add_eq_abs_abs_sub`, normalized signed indicator `hybridizationIndicator`,
   vanishing on pure-PM ($\phi^+ = \phi^-$) and pure-wound-field ($\phi^+ = -\phi^-$) designs,
   and attainment of the global maximum $1$ iff $(|\phi^+|, |\phi^-|) \in \{(\Phi_{\max}, 0),
   (0, \Phi_{\max})\}$.
3. **16-material rotor catalog and 2D Hexadecagon vs 6D Recursive Domain (Section 3.1, Figure 3)**:
   `RotorMaterial` (12 discrete permanent-magnet orientations at $1\text{ T}$, 2 DC conductors at
   $\pm 10\text{ A/mm}^2$, ferromagnetic iron-silicon steel, and air), the 2D regular hexadecagon
   Wachspress domain `hexadecagonPolygon` with vertex reproduction and center current neutrality,
   and the 16-leaf 6D hierarchical Neveu tree domain `rotorRecursiveTree` with internal node
   dimensions $2 + 1 + 2 + 1 = 6$.

## Main declarations

- `Papers.arxiv_2404_18625.hybridFluxObjective`,
  `Papers.arxiv_2404_18625.hybridFluxObjective_eq_neg_convex_comb`,
  `Papers.arxiv_2404_18625.hybridFluxObjective_one`,
  `Papers.arxiv_2404_18625.hybridFluxObjective_neg_one`,
  `Papers.arxiv_2404_18625.hybridFluxObjective_zero`,
  `Papers.arxiv_2404_18625.hasFDerivAt_hybridFluxObjective_recursiveInterp`:
  Eq. (4) multi-regime flux objective, regime specializations, and sensitivity chain rule.
- `Papers.arxiv_2404_18625.equalMagnitudeLocus`,
  `Papers.arxiv_2404_18625.hybridizationIndicator`,
  `Papers.arxiv_2404_18625.hybridizationIndicator_eq_zero_iff`,
  `Papers.arxiv_2404_18625.hybridizationIndicator_le_one`,
  `Papers.arxiv_2404_18625.hybridizationIndicator_eq_one_iff`:
  normalized signed distance hybridization indicator $sd_0$ and ideal-hybrid characterization.
- `Papers.arxiv_2404_18625.RotorMaterial`,
  `Papers.arxiv_2404_18625.card_rotorMaterial`,
  `Papers.arxiv_2404_18625.hexadecagonPolygon`,
  `Papers.arxiv_2404_18625.hexadecagonInterp`,
  `Papers.arxiv_2404_18625.hexadecagonInterp_zero_snd`,
  `Papers.arxiv_2404_18625.rotorRecursiveTree`,
  `Papers.arxiv_2404_18625.isNeveuTree_rotorRecursiveTree`,
  `Papers.arxiv_2404_18625.card_leaves_rotorRecursiveTree`,
  `Papers.arxiv_2404_18625.totalDim_rotorRecursiveTree`:
  16-material rotor catalog, 2D hexadecagon Wachspress domain, and 6D recursive tree domain.

## Source correspondence

- Section 3.1 (`Cherriere_SCEE24.tex`, lines 196–214, Eq. (4), Figure 3):
  `RotorMaterial`, `rotorPolarization`, `rotorCurrentDensity`, `hybridFluxObjective`,
  `hexadecagonPolygon`, `hexadecagonInterp`, `rotorRecursiveTree`.
- Section 3.2 (`Cherriere_SCEE24.tex`, lines 219–267): `hybridFluxObjective_one`,
  `hybridFluxObjective_neg_one`, `hybridFluxObjective_zero`, `hybridizationIndicator`,
  `hybridizationIndicator_eq_one_iff`.
-/

@[expose] public section

open scoped Topology InnerProductSpace Real

namespace Papers.arxiv_2404_18625

open Finset

/-! ### 1. Hybrid-excited flux objective $J_\gamma$ (Eq. (4)) -/

section HybridObjective

/-- Hybrid-excited rotor flux minimization objective (Eq. (4) of Cherrière, line 199):
$$J_\gamma(\phi^+, \phi^-) = -\left(\frac{\gamma + 1}{2}\phi^+ - \frac{\gamma - 1}{2}\phi^-\right)$$
for coefficient $\gamma \in [-1, 1]$, positive-supply outward flux $\phi^+$, and
negative-supply outward flux $\phi^-$. -/
noncomputable def hybridFluxObjective (γ ϕPlus ϕMinus : ℝ) : ℝ :=
  -((γ + 1) / 2 * ϕPlus - (γ - 1) / 2 * ϕMinus)

/-- Definitional unfolding of `hybridFluxObjective`. -/
theorem hybridFluxObjective_def (γ ϕPlus ϕMinus : ℝ) :
    hybridFluxObjective γ ϕPlus ϕMinus =
      -((γ + 1) / 2 * ϕPlus - (γ - 1) / 2 * ϕMinus) := rfl

@[simp, grind =]
theorem hybridFluxObjective_apply (γ ϕPlus ϕMinus : ℝ) :
    hybridFluxObjective γ ϕPlus ϕMinus =
      -((γ + 1) / 2 * ϕPlus - (γ - 1) / 2 * ϕMinus) := rfl

/-- Reformulation of $-J_\gamma(\phi^+, \phi^-)$ as a convex combination of $\phi^+$ and
$\phi^-$ for $\gamma \in [-1, 1]$. -/
theorem hybridFluxObjective_eq_neg_convex_comb (γ ϕPlus ϕMinus : ℝ) :
    hybridFluxObjective γ ϕPlus ϕMinus =
      -(((1 + γ) / 2) * ϕPlus + ((1 - γ) / 2) * ϕMinus) := by
  rw [hybridFluxObjective_def]
  ring

/-- For $\gamma \in [-1, 1]$, the weights $(1 + \gamma)/2$ and $(1 - \gamma)/2$ are nonnegative and
sum to $1$. -/
theorem hybridFluxObjective_weights_nonneg {γ : ℝ} (hγ : γ ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ (1 + γ) / 2 ∧ 0 ≤ (1 - γ) / 2 ∧ (1 + γ) / 2 + (1 - γ) / 2 = 1 := by
  rcases hγ with ⟨hlo, hhi⟩
  refine ⟨by linarith, by linarith, by ring⟩

/-- At $\gamma = 1$ (Section 3.2, line 221), $J_1(\phi^+, \phi^-) = -\phi^+$, so minimizing $J_1$
maximizes the outward flux $\phi^+$. -/
theorem hybridFluxObjective_one (ϕPlus ϕMinus : ℝ) :
    hybridFluxObjective 1 ϕPlus ϕMinus = -ϕPlus := by
  rw [hybridFluxObjective_def]
  ring

/-- At $\gamma = -1$ (Section 3.2, line 221), $J_{-1}(\phi^+, \phi^-) = -\phi^-$, so minimizing
$J_{-1}$ maximizes $\phi^-$. -/
theorem hybridFluxObjective_neg_one (ϕPlus ϕMinus : ℝ) :
    hybridFluxObjective (-1) ϕPlus ϕMinus = -ϕMinus := by
  rw [hybridFluxObjective_def]
  ring

/-- At $\gamma = 0$ (Section 3.2, line 223), $J_0(\phi^+, \phi^-) = -(\phi^+ + \phi^-) / 2$, so
minimizing $J_0$ maximizes the balanced combination $(\phi^+ + \phi^-) / 2$. -/
theorem hybridFluxObjective_zero (ϕPlus ϕMinus : ℝ) :
    hybridFluxObjective 0 ϕPlus ϕMinus = -(ϕPlus + ϕMinus) / 2 := by
  rw [hybridFluxObjective_def]
  ring

/-- For $\gamma \in [-1, 1]$, `hybridFluxObjective γ` is antitone in both $\phi^+$ and $\phi^-$. -/
theorem hybridFluxObjective_antitone_of_mem_Icc {γ : ℝ} (hγ : γ ∈ Set.Icc (-1 : ℝ) 1)
    {ϕPlus₁ ϕPlus₂ ϕMinus₁ ϕMinus₂ : ℝ}
    (hplus : ϕPlus₁ ≤ ϕPlus₂) (hminus : ϕMinus₁ ≤ ϕMinus₂) :
    hybridFluxObjective γ ϕPlus₂ ϕMinus₂ ≤ hybridFluxObjective γ ϕPlus₁ ϕMinus₁ := by
  obtain ⟨hw1, hw2, _⟩ := hybridFluxObjective_weights_nonneg hγ
  rw [hybridFluxObjective_eq_neg_convex_comb, hybridFluxObjective_eq_neg_convex_comb]
  have h1 : ((1 + γ) / 2) * ϕPlus₁ ≤ ((1 + γ) / 2) * ϕPlus₂ :=
    mul_le_mul_of_nonneg_left hplus hw1
  have h2 : ((1 - γ) / 2) * ϕMinus₁ ≤ ((1 - γ) / 2) * ϕMinus₂ :=
    mul_le_mul_of_nonneg_left hminus hw2
  linarith

/-- For $\gamma \in [-1, 1]$, $-J_\gamma(\phi^+, \phi^-)$ is bounded above by
$\max(\phi^+, \phi^-)$. -/
theorem neg_hybridFluxObjective_le_max {γ : ℝ} (hγ : γ ∈ Set.Icc (-1 : ℝ) 1)
    (ϕPlus ϕMinus : ℝ) :
    -hybridFluxObjective γ ϕPlus ϕMinus ≤ max ϕPlus ϕMinus := by
  obtain ⟨hw1, hw2, hsum⟩ := hybridFluxObjective_weights_nonneg hγ
  rw [hybridFluxObjective_eq_neg_convex_comb, neg_neg]
  calc
    ((1 + γ) / 2) * ϕPlus + ((1 - γ) / 2) * ϕMinus
        ≤ ((1 + γ) / 2) * max ϕPlus ϕMinus + ((1 - γ) / 2) * max ϕPlus ϕMinus := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
    _ = ((1 + γ) / 2 + (1 - γ) / 2) * max ϕPlus ϕMinus := by ring
    _ = max ϕPlus ϕMinus := by rw [hsum, one_mul]

/-- Fréchet derivative of $J_\gamma$ on $\mathbb{R} \times \mathbb{R}$. -/
theorem hasFDerivAt_hybridFluxObjective (γ ϕPlus₀ ϕMinus₀ : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ hybridFluxObjective γ p.1 p.2)
      (-((γ + 1) / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((γ - 1) / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (ϕPlus₀, ϕMinus₀) := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ -((γ + 1) / 2) * p.1)
      (-((γ + 1) / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) (ϕPlus₀, ϕMinus₀) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul (-((γ + 1) / 2))
  have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ ((γ - 1) / 2) * p.2)
      (((γ - 1) / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) (ϕPlus₀, ϕMinus₀) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul ((γ - 1) / 2)
  convert h1.add h2 using 2 with p
  simp only [Pi.add_apply, hybridFluxObjective_def]
  ring

/-- End-to-end design Fréchet derivative of $J_\gamma(\phi^+(x), \phi^-(x))$ when $\phi^\pm$ are
evaluated on the root recursive material interpolation $\tilde{\kappa}_\emptyset(a^\pm(x), \rho(x))$
via `drhoK`. -/
theorem hasFDerivAt_hybridFluxObjective_recursiveInterp {A V : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E : List ℕ+ → Type*} [∀ l, NormedAddCommGroup (E l)] [∀ l, NormedSpace ℝ (E l)]
    {T : Finset (List ℕ+)} (hT : IsNeveuTree T)
    (κ : List ℕ+ → A → V) (Dκ : List ℕ+ → (A →L[ℝ] V))
    (ω : ∀ l : List ℕ+, List ℕ+ → E l → ℝ) (Dω : ∀ l : List ℕ+, List ℕ+ → (E l →L[ℝ] ℝ))
    (aPlus aMinus : PiLp 2 (fun m : neveuInternalNodes T ↦ E m.1) → A)
    (DaPlus DaMinus : PiLp 2 (fun m : neveuInternalNodes T ↦ E m.1) →L[ℝ] A)
    (ϕPlus ϕMinus : V → ℝ) (DϕPlus DϕMinus : V →L[ℝ] ℝ)
    (γ : ℝ) (x₀ : PiLp 2 (fun m : neveuInternalNodes T ↦ E m.1))
    (haPlus : HasFDerivAt aPlus DaPlus x₀) (haMinus : HasFDerivAt aMinus DaMinus x₀)
    (hleafPlus : ∀ L ∈ neveuLeaves T, HasFDerivAt (fun s ↦ κ L s) (Dκ L) (aPlus x₀))
    (hleafMinus : ∀ L ∈ neveuLeaves T, HasFDerivAt (fun s ↦ κ L s) (Dκ L) (aMinus x₀))
    (hω : ∀ m : neveuInternalNodes T, ∀ i ∈ neveuChildren T m.1,
      HasFDerivAt (ω m.1 i) (Dω m.1 i) (x₀ m))
    (hϕPlus : HasFDerivAt ϕPlus DϕPlus
      (recursiveInterp T κ ω (aPlus x₀) (expandNeveuVars T x₀) []))
    (hϕMinus : HasFDerivAt ϕMinus DϕMinus
      (recursiveInterp T κ ω (aMinus x₀) (expandNeveuVars T x₀) [])) :
    HasFDerivAt
      (fun x ↦ hybridFluxObjective γ
        (ϕPlus (recursiveInterp T κ ω (aPlus x) (expandNeveuVars T x) []))
        (ϕMinus (recursiveInterp T κ ω (aMinus x) (expandNeveuVars T x) [])))
      (-((γ + 1) / 2) •
          (DϕPlus.comp
            ((recursiveInterp T (fun m (_ : A) ↦ Dκ m) ω (aPlus x₀) (expandNeveuVars T x₀) []).comp
                DaPlus +
              ∑ m : neveuInternalNodes T,
                (drhoK T κ ω Dω (aPlus x₀) (expandNeveuVars T x₀) [] 1 m.1).comp
                  (PiLp.proj 2 (fun m : neveuInternalNodes T ↦ E m.1) m))) +
        ((γ - 1) / 2) •
          (DϕMinus.comp
            ((recursiveInterp T (fun m (_ : A) ↦ Dκ m) ω (aMinus x₀) (expandNeveuVars T x₀) []).comp
                DaMinus +
              ∑ m : neveuInternalNodes T,
                (drhoK T κ ω Dω (aMinus x₀) (expandNeveuVars T x₀) [] 1 m.1).comp
                  (PiLp.proj 2 (fun m : neveuInternalNodes T ↦ E m.1) m))))
      x₀ := by
  have hdPlus := hasFDerivAt_stateObjective_recursiveInterp hT κ Dκ ω Dω aPlus DaPlus ϕPlus DϕPlus
    x₀ haPlus hleafPlus hω hϕPlus
  have hdMinus := hasFDerivAt_stateObjective_recursiveInterp hT κ Dκ ω Dω aMinus DaMinus
    ϕMinus DϕMinus x₀ haMinus hleafMinus hω hϕMinus
  have hpair := hdPlus.prodMk hdMinus
  have hobj := (hasFDerivAt_hybridFluxObjective γ
    (ϕPlus (recursiveInterp T κ ω (aPlus x₀) (expandNeveuVars T x₀) []))
    (ϕMinus (recursiveInterp T κ ω (aMinus x₀) (expandNeveuVars T x₀) []))).comp x₀ hpair
  have hfderiv :
      (-((γ + 1) / 2) •
          (DϕPlus.comp
            ((recursiveInterp T (fun m (_ : A) ↦ Dκ m) ω (aPlus x₀) (expandNeveuVars T x₀) []).comp
                DaPlus +
              ∑ m : neveuInternalNodes T,
                (drhoK T κ ω Dω (aPlus x₀) (expandNeveuVars T x₀) [] 1 m.1).comp
                  (PiLp.proj 2 (fun m : neveuInternalNodes T ↦ E m.1) m))) +
        ((γ - 1) / 2) •
          (DϕMinus.comp
            ((recursiveInterp T (fun m (_ : A) ↦ Dκ m) ω (aMinus x₀) (expandNeveuVars T x₀) []).comp
                DaMinus +
              ∑ m : neveuInternalNodes T,
                (drhoK T κ ω Dω (aMinus x₀) (expandNeveuVars T x₀) [] 1 m.1).comp
                  (PiLp.proj 2 (fun m : neveuInternalNodes T ↦ E m.1) m)))) =
      (-((γ + 1) / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          ((γ - 1) / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        ((DϕPlus.comp
            ((recursiveInterp T (fun m (_ : A) ↦ Dκ m) ω (aPlus x₀) (expandNeveuVars T x₀) []).comp
                DaPlus +
              ∑ m : neveuInternalNodes T,
                (drhoK T κ ω Dω (aPlus x₀) (expandNeveuVars T x₀) [] 1 m.1).comp
                  (PiLp.proj 2 (fun m : neveuInternalNodes T ↦ E m.1) m))).prod
          (DϕMinus.comp
            ((recursiveInterp T (fun m (_ : A) ↦ Dκ m) ω (aMinus x₀) (expandNeveuVars T x₀) []).comp
                DaMinus +
              ∑ m : neveuInternalNodes T,
                (drhoK T κ ω Dω (aMinus x₀) (expandNeveuVars T x₀) [] 1 m.1).comp
                  (PiLp.proj 2 (fun m : neveuInternalNodes T ↦ E m.1) m)))) :=
    ContinuousLinearMap.ext fun v ↦ by simp; ring
  rwa [hfderiv]

end HybridObjective

/-! ### 2. Hybridization indicator $sd_0$ (Section 3.2, lines 243–244) -/

section HybridizationIndicator

/-- The diagonal cross $\{(\phi^+, \phi^-) \in \mathbb{R}^2 \mid |\phi^+| = |\phi^-|\}$ in the
flux plane (Section 3.2, line 243). -/
def equalMagnitudeLocus : Set (ℝ × ℝ) :=
  {p | |p.1| = |p.2|}

/-- Definitional unfolding of `equalMagnitudeLocus`. -/
theorem equalMagnitudeLocus_def : equalMagnitudeLocus = {p : ℝ × ℝ | |p.1| = |p.2|} := rfl

@[simp, grind =]
theorem mem_equalMagnitudeLocus_iff {p : ℝ × ℝ} :
    p ∈ equalMagnitudeLocus ↔ |p.1| = |p.2| := Iff.rfl

/-- Euclidean distance identity to the two diagonal lines $\phi^+ = \phi^-$ and
$\phi^+ = -\phi^-$: $\min(|a - b|, |a + b|) = ||a| - |b||$. -/
theorem min_abs_sub_abs_add_eq_abs_abs_sub (a b : ℝ) :
    min |a - b| |a + b| = |(|a| - |b|)| := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (add_nonneg ha hb)]
    exact le_antisymm (min_le_left _ _) (le_min le_rfl (abs_le.mpr ⟨by linarith, by linarith⟩))
  · rw [abs_of_nonneg ha, abs_of_nonpos hb, sub_neg_eq_add,
      abs_of_nonneg (sub_nonneg.mpr (by linarith))]
    exact le_antisymm (min_le_right _ _) (le_min (abs_le.mpr ⟨by linarith, by linarith⟩) le_rfl)
  · have hneg : -a - b = -(a + b) := by ring
    rw [abs_of_nonpos ha, abs_of_nonneg hb, abs_of_nonpos (sub_nonpos.mpr (by linarith)),
      hneg, abs_neg]
    exact le_antisymm (min_le_right _ _) (le_min (abs_le.mpr ⟨by linarith, by linarith⟩) le_rfl)
  · rw [abs_of_nonpos ha, abs_of_nonpos hb, abs_of_nonpos (add_nonpos ha hb), sub_neg_eq_add,
      add_comm (-a) b, ← sub_eq_add_neg, abs_sub_comm b a]
    exact min_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- Normalized signed hybridization indicator $sd_0$ (Section 3.2, lines 243–244): equals
$\mathrm{sgn}(\phi^+ \phi^-) \, ||\phi^+| - |\phi^-|| / \Phi_{\max}$, vanishing on the
equal-magnitude locus $\{|\phi^+| = |\phi^-|\}$, positive when $\phi^+$ and $\phi^-$ share the
same polarity ($\phi^+ \phi^- \ge 0$), negative when they have opposite polarities
($\phi^+ \phi^- < 0$), and attaining its maximum $1$ iff $(|\phi^+|, |\phi^-|) \in
\{(\Phi_{\max}, 0), (0, \Phi_{\max})\}$. -/
noncomputable def hybridizationIndicator (Φmax ϕPlus ϕMinus : ℝ) : ℝ :=
  (if 0 ≤ ϕPlus * ϕMinus then 1 else -1) * |(|ϕPlus| - |ϕMinus|)| / Φmax

/-- Definitional unfolding of `hybridizationIndicator`. -/
theorem hybridizationIndicator_def (Φmax ϕPlus ϕMinus : ℝ) :
    hybridizationIndicator Φmax ϕPlus ϕMinus =
      (if 0 ≤ ϕPlus * ϕMinus then 1 else -1) * |(|ϕPlus| - |ϕMinus|)| / Φmax := rfl

/-- `hybridizationIndicator Φmax ϕPlus ϕMinus = 0` iff $(\phi^+, \phi^-)$ lies on the
equal-magnitude locus $\{|\phi^+| = |\phi^-|\}$. -/
theorem hybridizationIndicator_eq_zero_iff {Φmax ϕPlus ϕMinus : ℝ} (hΦ : 0 < Φmax) :
    hybridizationIndicator Φmax ϕPlus ϕMinus = 0 ↔ (ϕPlus, ϕMinus) ∈ equalMagnitudeLocus := by
  rw [hybridizationIndicator_def, mem_equalMagnitudeLocus_iff, div_eq_zero_iff, mul_eq_zero,
    abs_eq_zero, sub_eq_zero]
  have hΦ0 : Φmax ≠ 0 := ne_of_gt hΦ
  have hsgn : (if 0 ≤ ϕPlus * ϕMinus then (1 : ℝ) else -1) ≠ 0 := by
    split_ifs <;> norm_num
  tauto

/-- Pure permanent-magnet designs ($\phi^+ = \phi^-$) have $sd_0 = 0$. -/
@[simp, grind =]
theorem hybridizationIndicator_of_eq (Φmax ϕ : ℝ) :
    hybridizationIndicator Φmax ϕ ϕ = 0 := by
  simp [hybridizationIndicator_def]

/-- Pure wound-field designs ($\phi^+ = -\phi^-$) have $sd_0 = 0$. -/
@[simp, grind =]
theorem hybridizationIndicator_of_neg (Φmax ϕ : ℝ) :
    hybridizationIndicator Φmax ϕ (-ϕ) = 0 := by
  simp [hybridizationIndicator_def]

/-- Symmetry of $sd_0$ under swapping $\phi^+$ and $\phi^-$. -/
theorem hybridizationIndicator_swap (Φmax ϕPlus ϕMinus : ℝ) :
    hybridizationIndicator Φmax ϕMinus ϕPlus = hybridizationIndicator Φmax ϕPlus ϕMinus := by
  rw [hybridizationIndicator_def, hybridizationIndicator_def, mul_comm ϕMinus ϕPlus,
    abs_sub_comm]

/-- Invariance of $sd_0$ under global flux polarity reversal $(\phi^+, \phi^-) \mapsto
(-\phi^+, -\phi^-)$. -/
theorem hybridizationIndicator_neg_neg (Φmax ϕPlus ϕMinus : ℝ) :
    hybridizationIndicator Φmax (-ϕPlus) (-ϕMinus) = hybridizationIndicator Φmax ϕPlus ϕMinus := by
  simp [hybridizationIndicator_def]

/-- $sd_0$ is strictly positive iff $\phi^+$ and $\phi^-$ have compatible polarities
($0 \le \phi^+ \phi^-$) and unequal magnitudes ($|\phi^+| \ne |\phi^-|$). -/
theorem hybridizationIndicator_pos_iff {Φmax ϕPlus ϕMinus : ℝ} (hΦ : 0 < Φmax) :
    0 < hybridizationIndicator Φmax ϕPlus ϕMinus ↔ 0 ≤ ϕPlus * ϕMinus ∧ |ϕPlus| ≠ |ϕMinus| := by
  rw [hybridizationIndicator_def]
  split_ifs with hpol
  · rw [one_mul, div_pos_iff_of_pos_right hΦ, abs_pos, sub_ne_zero]
    exact ⟨fun h ↦ ⟨hpol, h⟩, fun ⟨_, h⟩ ↦ h⟩
  · rw [neg_one_mul, neg_div]
    have hnonpos : -(|(|ϕPlus| - |ϕMinus|)| / Φmax) ≤ 0 :=
      neg_nonpos.mpr (div_nonneg (abs_nonneg _) (le_of_lt hΦ))
    exact ⟨fun h ↦ absurd h (not_lt.mpr hnonpos), fun ⟨hp, _⟩ ↦ absurd hp hpol⟩

/-- Within the physical flux box $|\phi^+|, |\phi^-| \le \Phi_{\max}$, $sd_0$ is bounded above
by $1$. -/
theorem hybridizationIndicator_le_one {Φmax ϕPlus ϕMinus : ℝ} (hΦ : 0 < Φmax)
    (h1 : |ϕPlus| ≤ Φmax) (h2 : |ϕMinus| ≤ Φmax) :
    hybridizationIndicator Φmax ϕPlus ϕMinus ≤ 1 := by
  rw [hybridizationIndicator_def, div_le_one hΦ]
  have habs : |(|ϕPlus| - |ϕMinus|)| ≤ Φmax := by
    rw [abs_le]
    constructor <;> linarith [abs_nonneg ϕPlus, abs_nonneg ϕMinus]
  split_ifs
  · linarith
  · linarith [abs_nonneg (|ϕPlus| - |ϕMinus|)]

/-- Within the physical flux box $|\phi^+|, |\phi^-| \le \Phi_{\max}$, $sd_0$ attains its maximum
value $1$ iff $(|\phi^+| = \Phi_{\max} \text{ and } \phi^- = 0)$ or $(\phi^+ = 0 \text{ and }
|\phi^-| = \Phi_{\max})$, characterizing an ideal hybrid-excited rotor (Section 3.2,
line 244). -/
theorem hybridizationIndicator_eq_one_iff {Φmax ϕPlus ϕMinus : ℝ} (hΦ : 0 < Φmax)
    (h1 : |ϕPlus| ≤ Φmax) (h2 : |ϕMinus| ≤ Φmax) :
    hybridizationIndicator Φmax ϕPlus ϕMinus = 1 ↔
      (|ϕPlus| = Φmax ∧ ϕMinus = 0) ∨ (ϕPlus = 0 ∧ |ϕMinus| = Φmax) := by
  rw [hybridizationIndicator_def]
  constructor
  · intro heq
    split_ifs at heq with hpol
    · rw [one_mul, div_eq_one_iff_eq (ne_of_gt hΦ)] at heq
      rcases le_total |ϕMinus| |ϕPlus| with hle | hle
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at heq
        have hp : |ϕPlus| = Φmax := by linarith [abs_nonneg ϕMinus]
        have hm : |ϕMinus| = 0 := by linarith [abs_nonneg ϕMinus]
        exact Or.inl ⟨hp, abs_eq_zero.mp hm⟩
      · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at heq
        have hm : |ϕMinus| = Φmax := by linarith [abs_nonneg ϕPlus]
        have hp : |ϕPlus| = 0 := by linarith [abs_nonneg ϕPlus]
        exact Or.inr ⟨abs_eq_zero.mp hp, hm⟩
    · rw [neg_one_mul, neg_div] at heq
      have hnonpos : -(|(|ϕPlus| - |ϕMinus|)| / Φmax) ≤ 0 :=
        neg_nonpos.mpr (div_nonneg (abs_nonneg _) (le_of_lt hΦ))
      linarith
  · rintro (⟨hp, rfl⟩ | ⟨rfl, hm⟩)
    · simp [hp, abs_of_pos hΦ, div_self (ne_of_gt hΦ)]
    · simp [hm, abs_of_pos hΦ, div_self (ne_of_gt hΦ)]

end HybridizationIndicator

/-! ### 3. 16-material rotor catalog, 2D Hexadecagon, and 6D Recursive Domain -/

section SixteenMaterialDomains

local instance instFactFinrankTwo : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The 16 candidate materials in the hybrid-excited rotor optimization problem (Section 3.1,
line 196): 12 permanent magnet orientations (`pm 0`, ..., `pm 11`), 2 DC conductors with opposite
current densities (`conductorPos`, `conductorNeg`), ferromagnetic iron-silicon steel
(`ironSiliconSteel`), and air (`air`). -/
inductive RotorMaterial : Type
  | pm : Fin 12 → RotorMaterial
  | conductorPos : RotorMaterial
  | conductorNeg : RotorMaterial
  | ironSiliconSteel : RotorMaterial
  | air : RotorMaterial
  deriving DecidableEq

/-- Explicit equivalence between `Fin 16` and `RotorMaterial`. -/
def fin16EquivRotorMaterial : Fin 16 ≃ RotorMaterial where
  toFun k :=
    if h : (k : ℕ) < 12 then RotorMaterial.pm ⟨k, h⟩
    else if (k : ℕ) = 12 then RotorMaterial.conductorPos
    else if (k : ℕ) = 13 then RotorMaterial.conductorNeg
    else if (k : ℕ) = 14 then RotorMaterial.ironSiliconSteel
    else RotorMaterial.air
  invFun
    | RotorMaterial.pm k => ⟨k, by omega⟩
    | RotorMaterial.conductorPos => 12
    | RotorMaterial.conductorNeg => 13
    | RotorMaterial.ironSiliconSteel => 14
    | RotorMaterial.air => 15
  left_inv k := by
    fin_cases k <;> rfl
  right_inv m := by
    cases m with
    | pm k => fin_cases k <;> rfl
    | conductorPos => rfl
    | conductorNeg => rfl
    | ironSiliconSteel => rfl
    | air => rfl

instance instFintypeRotorMaterial : Fintype RotorMaterial :=
  Fintype.ofEquiv (Fin 16) fin16EquivRotorMaterial

/-- There are exactly $16$ candidate rotor materials. -/
theorem card_rotorMaterial : Fintype.card RotorMaterial = 16 :=
  Fintype.card_of_bijective fin16EquivRotorMaterial.bijective

/-- Remanent magnetic polarization vector (in Tesla) of each candidate rotor material: unit vector
at angle $2\pi k / 12$ for permanent magnet `pm k` ($B_r = 1\text{ T}$), and $0$ for non-magnetic
or soft-magnetic materials (Section 3.1, lines 196 & 203). -/
noncomputable def rotorPolarization : RotorMaterial → EuclideanSpace ℝ (Fin 2)
  | RotorMaterial.pm k =>
    WithLp.toLp 2 ![Real.cos (2 * Real.pi * (k : ℕ) / 12), Real.sin (2 * Real.pi * (k : ℕ) / 12)]
  | RotorMaterial.conductorPos => 0
  | RotorMaterial.conductorNeg => 0
  | RotorMaterial.ironSiliconSteel => 0
  | RotorMaterial.air => 0

/-- Direct-current density (in $\mathrm{A}/\mathrm{mm}^2$) of each candidate rotor material:
$+10$ for `conductorPos`, $-10$ for `conductorNeg`, and $0$ otherwise (Section 3.1, lines 196 &
203). -/
def rotorCurrentDensity : RotorMaterial → ℝ
  | RotorMaterial.pm _ => 0
  | RotorMaterial.conductorPos => 10
  | RotorMaterial.conductorNeg => -10
  | RotorMaterial.ironSiliconSteel => 0
  | RotorMaterial.air => 0

/-- The 2D regular hexadecagon interpolation domain (Figure 3 left, line 208): centered regular
$16$-gon of radius $1$ in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def hexadecagonPolygon : Polygon (EuclideanSpace ℝ (Fin 2)) 16 :=
  Polygon.regular 16 0 1 0

/-- `hexadecagonPolygon` is strictly positively convex with respect to
`EuclideanGeometry.stdPlaneOrientation`. -/
theorem isStrictlyPosConvex_hexadecagonPolygon :
    hexadecagonPolygon.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation := by
  simpa [hexadecagonPolygon] using
    Polygon.isStrictlyPosConvex_regular (n := 16) (by decide) 0 (r := 1) zero_lt_one 0

/-- Wachspress barycentric interpolation of `(rotorPolarization, rotorCurrentDensity)` on the 2D
hexadecagon domain `hexadecagonPolygon` (Section 3.1, Figure 3 left). -/
noncomputable def hexadecagonInterp (ρ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) × ℝ :=
  wachspressPolytopeInterp EuclideanGeometry.stdPlaneOrientation hexadecagonPolygon
    (fun k (_ : Unit) ↦
      (rotorPolarization (fin16EquivRotorMaterial k),
       rotorCurrentDensity (fin16EquivRotorMaterial k)))
    () ρ

/-- At vertex $k$ of `hexadecagonPolygon`, `hexadecagonInterp` reproduces the exact polarization
and current density of `fin16EquivRotorMaterial k`. -/
theorem hexadecagonInterp_vertex (k : Fin 16) :
    hexadecagonInterp (hexadecagonPolygon k) =
      (rotorPolarization (fin16EquivRotorMaterial k),
       rotorCurrentDensity (fin16EquivRotorMaterial k)) :=
  wachspressPolytopeInterp_vertex isStrictlyPosConvex_hexadecagonPolygon _ () k

/-- On all of `hexadecagonPolygon.hull ℝ`, `hexadecagonInterp ρ` lies in the convex hull of the
$16$ candidate material property pairs. -/
theorem hexadecagonInterp_mem_convexHull {ρ : EuclideanSpace ℝ (Fin 2)}
    (hρ : ρ ∈ hexadecagonPolygon.hull ℝ) :
    hexadecagonInterp ρ ∈
      convexHull ℝ
        (Set.range fun m : RotorMaterial ↦ (rotorPolarization m, rotorCurrentDensity m)) := by
  have hmem := wachspressPolytopeInterp_mem_convexHull isStrictlyPosConvex_hexadecagonPolygon
    (fun k (_ : Unit) ↦
      (rotorPolarization (fin16EquivRotorMaterial k),
       rotorCurrentDensity (fin16EquivRotorMaterial k))) () hρ
  rw [hexadecagonInterp]
  convert hmem using 2
  ext p
  simp only [Set.mem_range]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨fin16EquivRotorMaterial.symm m, by simpa using hm⟩,
    fun ⟨k, hk⟩ ↦ ⟨fin16EquivRotorMaterial k, hk⟩⟩

/-- At the center $0$ of the 2D hexadecagon, the net interpolated current density vanishes because
the two opposite conductors $\pm 10\text{ A/mm}^2$ receive equal Wachspress weight $1/16$. -/
theorem hexadecagonInterp_zero_snd :
    (hexadecagonInterp 0).2 = 0 := by
  rw [hexadecagonInterp, wachspressPolytopeInterp_def, Prod.snd_sum]
  simp only [Prod.smul_snd, smul_eq_mul]
  have hcoord : ∀ k : Fin 16,
      hexadecagonPolygon.wachspressCoord EuclideanGeometry.stdPlaneOrientation k 0 = 1 / 16 := by
    intro k
    simpa [hexadecagonPolygon] using
      Polygon.wachspressCoord_regular_sixteen (r := 1) zero_lt_one 0 k
  simp_rw [hcoord]
  rw [← Finset.mul_sum]
  let jInt : RotorMaterial → ℤ
    | RotorMaterial.pm _ => 0
    | RotorMaterial.conductorPos => 10
    | RotorMaterial.conductorNeg => -10
    | RotorMaterial.ironSiliconSteel => 0
    | RotorMaterial.air => 0
  have hcast : ∀ m : RotorMaterial, rotorCurrentDensity m = (jInt m : ℝ) := by
    intro m; cases m <;> norm_num [rotorCurrentDensity, jInt]
  simp_rw [hcast, ← Int.cast_sum]
  have hsum : (∑ k : Fin 16, jInt (fin16EquivRotorMaterial k)) = 0 := by decide
  rw [hsum, Int.cast_zero, mul_zero]

/-- The 6D hierarchical Neveu tree for the 16-material rotor interpolation (Figure 3 right,
line 208):
- Root `[]` (2D triangle): separates steel (`[1]`), air (`[2]`), and active materials (`[3]`).
- Node `[3]` (1D segment): separates permanent magnets (`[3, 1]`) and conductors (`[3, 2]`).
- Node `[3, 1]` (2D regular 12-gon): separates the 12 magnet orientations `[3, 1, 1]`, ...,
  `[3, 1, 12]`.
- Node `[3, 2]` (1D segment): separates positive and negative conductors `[3, 2, 1]`,
  `[3, 2, 2]`. -/
def rotorRecursiveTree : Finset (List ℕ+) :=
  {[], [1], [2], [3], [3, 1], [3, 2],
   [3, 1, 1], [3, 1, 2], [3, 1, 3], [3, 1, 4], [3, 1, 5], [3, 1, 6],
   [3, 1, 7], [3, 1, 8], [3, 1, 9], [3, 1, 10], [3, 1, 11], [3, 1, 12],
   [3, 2, 1], [3, 2, 2]}

/-- `rotorRecursiveTree` is a valid finite rooted Neveu tree. -/
theorem isNeveuTree_rotorRecursiveTree : IsNeveuTree rotorRecursiveTree := by
  refine ⟨by decide, fun u v huv hv ↦ ?_⟩
  have hclosed : ∀ w ∈ rotorRecursiveTree, ∀ p ∈ w.inits, p ∈ rotorRecursiveTree := by decide
  rw [← List.mem_inits] at huv
  exact hclosed v hv u huv

/-- `rotorRecursiveTree` has $16$ leaves corresponding to the $16$ candidate materials. -/
theorem card_leaves_rotorRecursiveTree : (neveuLeaves rotorRecursiveTree).card = 16 := by
  decide

/-- `rotorRecursiveTree` has $4$ internal nodes: `[]`, `[3]`, `[3, 1]`, and `[3, 2]`. -/
theorem internalNodes_rotorRecursiveTree :
    neveuInternalNodes rotorRecursiveTree = {[], [3], [3, 1], [3, 2]} := by
  decide

/-- Local geometric dimension assigned to each node of `rotorRecursiveTree`: $2$ at root `[]`
(triangle), $1$ at `[3]` (segment), $2$ at `[3, 1]` (12-gon), $1$ at `[3, 2]` (segment), and $0$
at leaves. -/
def rotorNodeDim : List ℕ+ → ℕ
  | [] => 2
  | [3] => 1
  | [3, 1] => 2
  | [3, 2] => 1
  | _ => 0

/-- The total dimension of the hierarchical optimization domain across all internal nodes of
`rotorRecursiveTree` is $2 + 1 + 2 + 1 = 6$ (Figure 3 right, line 208). -/
theorem totalDim_rotorRecursiveTree :
    ∑ l ∈ neveuInternalNodes rotorRecursiveTree, rotorNodeDim l = 6 := by
  rw [internalNodes_rotorRecursiveTree]
  decide

end SixteenMaterialDomains

end Papers.arxiv_2404_18625
