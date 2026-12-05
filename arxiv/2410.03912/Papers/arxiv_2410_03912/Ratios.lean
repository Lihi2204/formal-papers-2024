module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kyla Pohl and Ben Young,
"Jack combinatorics of the equivariant edge measure", arXiv:2410.03912 (v1),
https://arxiv.org/abs/2410.03912v1. Original paper copyright (c) 2024 Kyla Pohl and Ben Young,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2410_03912/README.md.
-/

public import Papers.arxiv_2410_03912.Preliminaries

/-!
# Single-Box Corner Ratio for the Jack–Plancherel Measure

This module formalizes the single-box corner-removal ratio formula in Section 3.1 of
Kyla Pohl and Ben Young, *Jack combinatorics of the equivariant edge measure*
(`arXiv:2410.03912v1`, `maincopy.tex`):

- **Jack–Plancherel corner-product ratio (`jackRatioFactorWith`, `jackRatioFactor`)**:
  for Young diagrams $\mu \subseteq \lambda$ with $|\mu| + 1 = |\lambda|$ and removed ordered
  inside corner $(\rho_\ell, \gamma_\ell)$ ($1 \le \ell \le m = \mathrm{cornerCount}(\lambda)$),
  the ratio $w_{\mathrm{Jack}}(\lambda) / w_{\mathrm{Jack}}(\mu)$ factors over the ordered inside
  corners $1 \le k \le m$ as $\prod_{k=1}^m A(k)$, together with the $(u v)^{-1}$ boundary
  specialization of $A(\ell)$ when $\rho_{\ell+1} = \rho_\ell - 1$ and
  $\gamma_{\ell-1} = \gamma_\ell - 1$.

## Main declarations

- `cornerRowLeft`, `mem_cornerRowLeft`, `cornerColAbove`, `mem_cornerColAbove`,
  `jackPlancherelWeight_div_eq_row_col_prod`,
  `jackPlancherelMeasure_div_eq_row_col_prod`.
- `jackRatioFactorWith`, `jackRatioFactor`,
  `jackRatioFactorWith_of_lt`, `jackRatioFactorWith_of_gt`,
  `jackRatioFactorWith_of_eq`, `jackRatioFactor_of_lt`,
  `jackRatioFactor_of_gt`, `jackRatioFactor_of_eq`,
  `jackRatioFactorWith_eq_inv_mul_of_adj`,
  `jackRatioFactor_eq_inv_mul_of_adj`,
  `jackRatioFactorWith_ne_zero`, `jackRatioFactor_ne_zero`,
  `jackPlancherelWeight_div_eq_prod`,
  `jackPlancherelMeasure_div_eq_prod`.

## Source correspondence

Source file: `maincopy.tex` (`arXiv:2410.03912v1`):
- `\label{JPWR}`, `\label{eq:JPWRproofstep}` (`maincopy.tex` lines 451–563):
  `cornerRowLeft`, `cornerColAbove`,
  `jackPlancherelWeight_div_eq_row_col_prod`,
  `jackPlancherelMeasure_div_eq_row_col_prod`,
  `jackRatioFactorWith`, `jackRatioFactor`,
  `jackRatioFactorWith_eq_inv_mul_of_adj`,
  `jackRatioFactor_eq_inv_mul_of_adj`,
  `jackRatioFactorWith_ne_zero`, `jackRatioFactor_ne_zero`,
  `jackPlancherelWeight_div_eq_prod`,
  `jackPlancherelMeasure_div_eq_prod`.

## Formalization notes

None in Section 3.1; Proposition 4 holds verbatim as printed.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2410_03912

open YoungDiagram PaperLib.YoungDiagram PaperLib.JackPlancherel

/-! ### 1. Ratio of Jack–Plancherel Measures -/

section JackRatio

/-- The set $\mathrm{Row}(c) = \{(c_1, j) \mid 0 \le j < c_2\}$ of cells strictly to the left of
`c` in the same row (`\label{fig:examplerowandcol}`, `maincopy.tex` lines 476–504). -/
def cornerRowLeft (c : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range c.2).image (fun j ↦ (c.1, j))

/-- Membership characterization for `cornerRowLeft c`. -/
@[simp, grind =]
theorem mem_cornerRowLeft {c d : ℕ × ℕ} :
    d ∈ cornerRowLeft c ↔ d.1 = c.1 ∧ d.2 < c.2 := by
  rw [cornerRowLeft, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨rfl, Finset.mem_range.mp hj⟩
  · rintro ⟨hd1, hd2⟩
    exact ⟨d.2, Finset.mem_range.mpr hd2, Prod.ext hd1.symm rfl⟩

/-- The set $\mathrm{Col}(c) = \{(i, c_2) \mid 0 \le i < c_1\}$ of cells strictly above `c` in
the same column (`\label{fig:examplerowandcol}`, `maincopy.tex` lines 476–504). -/
def cornerColAbove (c : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range c.1).image (fun i ↦ (i, c.2))

/-- Membership characterization for `cornerColAbove c`. -/
@[simp, grind =]
theorem mem_cornerColAbove {c d : ℕ × ℕ} :
    d ∈ cornerColAbove c ↔ d.1 < c.1 ∧ d.2 = c.2 := by
  rw [cornerColAbove, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨Finset.mem_range.mp hi, rfl⟩
  · rintro ⟨hd1, hd2⟩
    exact ⟨d.1, Finset.mem_range.mpr hd1, Prod.ext rfl hd2.symm⟩

section JackRatioParametric

variable {K : Type*} [Field K]

private lemma natLinearIndep_of_subIndep {u v : K}
    (huv : ∀ a b : ℤ, (a, b) ≠ (0, 0) → (a : K) * u - (b : K) * v ≠ 0) :
    ∀ p q : ℕ, (p, q) ≠ (0, 0) → (p : K) * u + (q : K) * v ≠ 0 := fun p q hpq ↦ by
  convert huv (p : ℤ) (-(q : ℤ)) fun h ↦
    hpq (Prod.ext (Int.ofNat.inj (congrArg Prod.fst h))
      (Int.ofNat.inj (neg_eq_zero.mp (congrArg Prod.snd h)))) using 1
  push_cast
  ring

/-- **Row and column hook-ratio cancellation (`maincopy.tex` line 508, parametric field form)**:
for `μ ≤ lam` with `μ.card + 1 = lam.card` and removed corner `c = removedCornerCell μ lam`,
$$\frac{w_{\mathrm{Jack}}(u, v; \lambda)}{w_{\mathrm{Jack}}(u, v; \mu)} =
  \frac{1}{u v}
  \prod_{\square \in \mathrm{Row}(c)} \frac{h^*_\mu(\square) h_*^\mu(\square)}
    {h^*_\lambda(\square) h_*^\lambda(\square)}
  \prod_{\square \in \mathrm{Col}(c)} \frac{h^*_\mu(\square) h_*^\mu(\square)}
    {h^*_\lambda(\square) h_*^\lambda(\square)}.$$ -/
theorem jackPlancherelWeight_div_eq_row_col_prod {u v : K}
    (huv : ∀ a b : ℤ, (a, b) ≠ (0, 0) → (a : K) * u - (b : K) * v ≠ 0)
    {μ lam : YoungDiagram} (hcard : μ.card + 1 = lam.card) (hle : μ ≤ lam) :
    jackPlancherelWeight u v lam / jackPlancherelWeight u v μ =
      (u * v)⁻¹ *
        (∏ sq ∈ cornerRowLeft (removedCornerCell μ lam),
          (upperHookLength u v μ sq * lowerHookLength u v μ sq) /
            (upperHookLength u v lam sq * lowerHookLength u v lam sq)) *
        (∏ sq ∈ cornerColAbove (removedCornerCell μ lam),
          (upperHookLength u v μ sq * lowerHookLength u v μ sq) /
            (upperHookLength u v lam sq * lowerHookLength u v lam sq)) := by
  have hc : lam.IsCorner (removedCornerCell μ lam) := isCorner_removedCornerCell hcard hle
  have herase : lam.erase (removedCornerCell μ lam) = μ := erase_removedCornerCell hcard hle
  have hdiv := PaperLib.YoungDiagram.IsCorner.jackPlancherelWeight_div_erase hc
    (natLinearIndep_of_subIndep huv)
  rw [herase] at hdiv
  rw [hdiv, cornerRowLeft, cornerColAbove,
    Finset.prod_image (fun j₁ _ j₂ _ h ↦ congrArg Prod.snd h),
    Finset.prod_image (fun i₁ _ i₂ _ h ↦ congrArg Prod.fst h)]

/-- Parametric corner-indexed factor $A(k)$ in the single-box Jack–Plancherel ratio formula for a
Young diagram `lam`, removed corner index `ℓ`, and corner index `k`. -/
noncomputable def jackRatioFactorWith (u v : K) (lam : YoungDiagram) (ℓ k : ℕ) : K :=
  PaperLib.YoungDiagram.jackRatioFactor u v lam ℓ k

/-- Defining equation for `jackRatioFactorWith`. -/
theorem jackRatioFactorWith_def (u v : K) (lam : YoungDiagram) (ℓ k : ℕ) :
    jackRatioFactorWith u v lam ℓ k =
      if k < ℓ then
        (((cornerRowZ lam ℓ - cornerRowZ lam k - 1 : ℤ) : K) * u -
            ((cornerColZ lam ℓ - cornerColZ lam k - 1 : ℤ) : K) * v) *
          (((cornerRowZ lam ℓ - cornerRowZ lam k : ℤ) : K) * u -
            ((cornerColZ lam ℓ - cornerColZ lam k : ℤ) : K) * v) /
          ((((cornerRowZ lam ℓ - cornerRowZ lam k - 1 : ℤ) : K) * u -
              ((cornerColZ lam ℓ - cornerColZ lam (k - 1) - 1 : ℤ) : K) * v) *
            (((cornerRowZ lam ℓ - cornerRowZ lam k : ℤ) : K) * u -
              ((cornerColZ lam ℓ - cornerColZ lam (k - 1) : ℤ) : K) * v))
      else if ℓ < k then
        (((cornerRowZ lam ℓ - cornerRowZ lam k : ℤ) : K) * u -
            ((cornerColZ lam ℓ - cornerColZ lam k : ℤ) : K) * v) *
          (((cornerRowZ lam ℓ - cornerRowZ lam k - 1 : ℤ) : K) * u -
            ((cornerColZ lam ℓ - cornerColZ lam k - 1 : ℤ) : K) * v) /
          ((((cornerRowZ lam ℓ - cornerRowZ lam (k + 1) : ℤ) : K) * u -
              ((cornerColZ lam ℓ - cornerColZ lam k : ℤ) : K) * v) *
            (((cornerRowZ lam ℓ - cornerRowZ lam (k + 1) - 1 : ℤ) : K) * u -
              ((cornerColZ lam ℓ - cornerColZ lam k - 1 : ℤ) : K) * v))
      else
        (1 / (((cornerRowZ lam ℓ - cornerRowZ lam (ℓ + 1) : ℤ) : K) * u *
            (((cornerRowZ lam ℓ - cornerRowZ lam (ℓ + 1) - 1 : ℤ) : K) * u + v))) *
          ((u * v) / ((u + ((cornerColZ lam ℓ - cornerColZ lam (ℓ - 1) - 1 : ℤ) : K) * v) *
            (((cornerColZ lam ℓ - cornerColZ lam (ℓ - 1) : ℤ) : K) * v))) :=
  PaperLib.YoungDiagram.jackRatioFactor_def u v lam ℓ k

/-- Evaluation of `jackRatioFactorWith` in the regime `k < ℓ`. -/
theorem jackRatioFactorWith_of_lt (u v : K) (lam : YoungDiagram) {ℓ k : ℕ} (h : k < ℓ) :
    jackRatioFactorWith u v lam ℓ k =
      (((cornerRowZ lam ℓ - cornerRowZ lam k - 1 : ℤ) : K) * u -
          ((cornerColZ lam ℓ - cornerColZ lam k - 1 : ℤ) : K) * v) *
        (((cornerRowZ lam ℓ - cornerRowZ lam k : ℤ) : K) * u -
          ((cornerColZ lam ℓ - cornerColZ lam k : ℤ) : K) * v) /
        ((((cornerRowZ lam ℓ - cornerRowZ lam k - 1 : ℤ) : K) * u -
            ((cornerColZ lam ℓ - cornerColZ lam (k - 1) - 1 : ℤ) : K) * v) *
          (((cornerRowZ lam ℓ - cornerRowZ lam k : ℤ) : K) * u -
            ((cornerColZ lam ℓ - cornerColZ lam (k - 1) : ℤ) : K) * v)) :=
  PaperLib.YoungDiagram.jackRatioFactor_of_lt u v lam h

/-- Evaluation of `jackRatioFactorWith` in the regime `ℓ < k`. -/
theorem jackRatioFactorWith_of_gt (u v : K) (lam : YoungDiagram) {ℓ k : ℕ} (h : ℓ < k) :
    jackRatioFactorWith u v lam ℓ k =
      (((cornerRowZ lam ℓ - cornerRowZ lam k : ℤ) : K) * u -
          ((cornerColZ lam ℓ - cornerColZ lam k : ℤ) : K) * v) *
        (((cornerRowZ lam ℓ - cornerRowZ lam k - 1 : ℤ) : K) * u -
          ((cornerColZ lam ℓ - cornerColZ lam k - 1 : ℤ) : K) * v) /
        ((((cornerRowZ lam ℓ - cornerRowZ lam (k + 1) : ℤ) : K) * u -
            ((cornerColZ lam ℓ - cornerColZ lam k : ℤ) : K) * v) *
          (((cornerRowZ lam ℓ - cornerRowZ lam (k + 1) - 1 : ℤ) : K) * u -
            ((cornerColZ lam ℓ - cornerColZ lam k - 1 : ℤ) : K) * v)) :=
  PaperLib.YoungDiagram.jackRatioFactor_of_gt u v lam h

/-- Evaluation of `jackRatioFactorWith` at the removed corner `k = ℓ`. -/
@[simp, grind =]
theorem jackRatioFactorWith_of_eq (u v : K) (lam : YoungDiagram) (ℓ : ℕ) :
    jackRatioFactorWith u v lam ℓ ℓ =
      (1 / (((cornerRowZ lam ℓ - cornerRowZ lam (ℓ + 1) : ℤ) : K) * u *
          (((cornerRowZ lam ℓ - cornerRowZ lam (ℓ + 1) - 1 : ℤ) : K) * u + v))) *
        ((u * v) / ((u + ((cornerColZ lam ℓ - cornerColZ lam (ℓ - 1) - 1 : ℤ) : K) * v) *
          (((cornerColZ lam ℓ - cornerColZ lam (ℓ - 1) : ℤ) : K) * v))) :=
  PaperLib.YoungDiagram.jackRatioFactor_of_eq u v lam ℓ

/-- When the adjacent corner steps satisfy $\rho_{\ell+1} = \rho_\ell - 1$ and
$\gamma_{\ell-1} = \gamma_\ell - 1$, the $k = \ell$ factor `jackRatioFactorWith u v lam ℓ ℓ`
simplifies to `(u * v)⁻¹`. -/
theorem jackRatioFactorWith_eq_inv_mul_of_adj {u v : K} (hu : u ≠ 0) (hv : v ≠ 0)
    {lam : YoungDiagram} {ℓ : ℕ}
    (hrow : cornerRowZ lam (ℓ + 1) = cornerRowZ lam ℓ - 1)
    (hcol : cornerColZ lam (ℓ - 1) = cornerColZ lam ℓ - 1) :
    jackRatioFactorWith u v lam ℓ ℓ = (u * v)⁻¹ :=
  PaperLib.YoungDiagram.jackRatioFactor_eq_inv_mul_of_adj hu hv hrow hcol

/-- Under $\mathbb{Z}$-linear independence of `u` and `v`, every factor
`jackRatioFactorWith u v lam ℓ k` with `ℓ, k ∈ Finset.Icc 1 lam.cornerCount` is nonzero. -/
theorem jackRatioFactorWith_ne_zero {u v : K}
    (huv : ∀ a b : ℤ, (a, b) ≠ (0, 0) → (a : K) * u - (b : K) * v ≠ 0)
    {lam : YoungDiagram} {ℓ k : ℕ}
    (hℓ : ℓ ∈ Finset.Icc 1 (cornerCount lam)) (hk : k ∈ Finset.Icc 1 (cornerCount lam)) :
    jackRatioFactorWith u v lam ℓ k ≠ 0 :=
  PaperLib.YoungDiagram.jackRatioFactor_ne_zero (natLinearIndep_of_subIndep huv) hℓ hk

/-- **Ratio of Jack–Plancherel weights (parametric field form)**: for Young diagrams `μ ≤ lam`
with `μ.card + 1 = lam.card` and $\mathbb{Z}$-linearly independent parameters `u, v ∈ K`,
$$\frac{w_{\mathrm{Jack}}(u, v; \lambda)}{w_{\mathrm{Jack}}(u, v; \mu)} =
  \prod_{k=1}^{\mathrm{cornerCount}(\lambda)} A(k).$$ -/
theorem jackPlancherelWeight_div_eq_prod {u v : K}
    (huv : ∀ a b : ℤ, (a, b) ≠ (0, 0) → (a : K) * u - (b : K) * v ≠ 0)
    {μ lam : YoungDiagram} (hcard : μ.card + 1 = lam.card) (hle : μ ≤ lam) :
    jackPlancherelWeight u v lam / jackPlancherelWeight u v μ =
      ∏ k ∈ Finset.Icc 1 (cornerCount lam),
        jackRatioFactorWith u v lam (removedCornerIdx μ lam) k :=
  PaperLib.YoungDiagram.jackPlancherelWeight_div_eq_prod_corners
    (natLinearIndep_of_subIndep huv) hcard hle

end JackRatioParametric

/-- Canonical corner-indexed factor $A(k) \in \mathbb{Q}(u, v)$ in the Jack–Plancherel ratio
formula for `μ ≤ lam` with removed corner index `ℓ = removedCornerIdx μ lam`. -/
noncomputable def jackRatioFactor (μ lam : YoungDiagram) (k : ℕ) : EdgeParamField :=
  jackRatioFactorWith edgeParamU edgeParamV lam (removedCornerIdx μ lam) k

/-- Defining equation for `jackRatioFactor`. -/
theorem jackRatioFactor_def (μ lam : YoungDiagram) (k : ℕ) :
    jackRatioFactor μ lam k =
      jackRatioFactorWith edgeParamU edgeParamV lam (removedCornerIdx μ lam) k := by
  rfl

/-- Evaluation of `jackRatioFactor μ lam k` when `k < removedCornerIdx μ lam`. -/
theorem jackRatioFactor_of_lt (μ lam : YoungDiagram) {k : ℕ} (h : k < removedCornerIdx μ lam) :
    jackRatioFactor μ lam k =
      (((cornerRowZ lam (removedCornerIdx μ lam) - cornerRowZ lam k - 1 : ℤ) : EdgeParamField) *
            edgeParamU -
          ((cornerColZ lam (removedCornerIdx μ lam) - cornerColZ lam k - 1 : ℤ) : EdgeParamField) *
            edgeParamV) *
        (((cornerRowZ lam (removedCornerIdx μ lam) - cornerRowZ lam k : ℤ) : EdgeParamField) *
            edgeParamU -
          ((cornerColZ lam (removedCornerIdx μ lam) - cornerColZ lam k : ℤ) : EdgeParamField) *
            edgeParamV) /
        ((((cornerRowZ lam (removedCornerIdx μ lam) - cornerRowZ lam k - 1 : ℤ) : EdgeParamField) *
              edgeParamU -
            ((cornerColZ lam (removedCornerIdx μ lam) - cornerColZ lam (k - 1) - 1 : ℤ) :
                EdgeParamField) * edgeParamV) *
          (((cornerRowZ lam (removedCornerIdx μ lam) - cornerRowZ lam k : ℤ) : EdgeParamField) *
              edgeParamU -
            ((cornerColZ lam (removedCornerIdx μ lam) - cornerColZ lam (k - 1) : ℤ) :
                EdgeParamField) * edgeParamV)) :=
  jackRatioFactorWith_of_lt edgeParamU edgeParamV lam h

/-- Evaluation of `jackRatioFactor μ lam k` when `removedCornerIdx μ lam < k`. -/
theorem jackRatioFactor_of_gt (μ lam : YoungDiagram) {k : ℕ} (h : removedCornerIdx μ lam < k) :
    jackRatioFactor μ lam k =
      (((cornerRowZ lam (removedCornerIdx μ lam) - cornerRowZ lam k : ℤ) : EdgeParamField) *
            edgeParamU -
          ((cornerColZ lam (removedCornerIdx μ lam) - cornerColZ lam k : ℤ) : EdgeParamField) *
            edgeParamV) *
        (((cornerRowZ lam (removedCornerIdx μ lam) - cornerRowZ lam k - 1 : ℤ) : EdgeParamField) *
            edgeParamU -
          ((cornerColZ lam (removedCornerIdx μ lam) - cornerColZ lam k - 1 : ℤ) : EdgeParamField) *
            edgeParamV) /
        ((((cornerRowZ lam (removedCornerIdx μ lam) - cornerRowZ lam (k + 1) : ℤ) :
                EdgeParamField) * edgeParamU -
            ((cornerColZ lam (removedCornerIdx μ lam) - cornerColZ lam k : ℤ) : EdgeParamField) *
              edgeParamV) *
          (((cornerRowZ lam (removedCornerIdx μ lam) - cornerRowZ lam (k + 1) - 1 : ℤ) :
                EdgeParamField) * edgeParamU -
            ((cornerColZ lam (removedCornerIdx μ lam) - cornerColZ lam k - 1 : ℤ) :
                EdgeParamField) * edgeParamV)) :=
  jackRatioFactorWith_of_gt edgeParamU edgeParamV lam h

/-- Evaluation of `jackRatioFactor μ lam` at `k = removedCornerIdx μ lam`. -/
@[simp, grind =]
theorem jackRatioFactor_of_eq (μ lam : YoungDiagram) :
    jackRatioFactor μ lam (removedCornerIdx μ lam) =
      (1 / (((cornerRowZ lam (removedCornerIdx μ lam) -
              cornerRowZ lam (removedCornerIdx μ lam + 1) : ℤ) : EdgeParamField) * edgeParamU *
          (((cornerRowZ lam (removedCornerIdx μ lam) -
              cornerRowZ lam (removedCornerIdx μ lam + 1) - 1 : ℤ) : EdgeParamField) * edgeParamU +
            edgeParamV))) *
        ((edgeParamU * edgeParamV) /
          ((edgeParamU +
              ((cornerColZ lam (removedCornerIdx μ lam) -
                  cornerColZ lam (removedCornerIdx μ lam - 1) - 1 : ℤ) : EdgeParamField) *
                edgeParamV) *
            (((cornerColZ lam (removedCornerIdx μ lam) -
                cornerColZ lam (removedCornerIdx μ lam - 1) : ℤ) : EdgeParamField) *
              edgeParamV))) :=
  jackRatioFactorWith_of_eq edgeParamU edgeParamV lam (removedCornerIdx μ lam)

/-- Boundary specialization of `jackRatioFactor μ lam (removedCornerIdx μ lam)` to
`(edgeParamU * edgeParamV)⁻¹` when $\rho_{\ell+1} = \rho_\ell - 1$ and
$\gamma_{\ell-1} = \gamma_\ell - 1$. -/
theorem jackRatioFactor_eq_inv_mul_of_adj {μ lam : YoungDiagram}
    (hrow : cornerRowZ lam (removedCornerIdx μ lam + 1) =
      cornerRowZ lam (removedCornerIdx μ lam) - 1)
    (hcol : cornerColZ lam (removedCornerIdx μ lam - 1) =
      cornerColZ lam (removedCornerIdx μ lam) - 1) :
    jackRatioFactor μ lam (removedCornerIdx μ lam) = (edgeParamU * edgeParamV)⁻¹ :=
  jackRatioFactorWith_eq_inv_mul_of_adj edgeParamU_ne_zero edgeParamV_ne_zero hrow hcol

/-- For `μ ≤ lam` with `μ.card + 1 = lam.card`, every corner factor `jackRatioFactor μ lam k`
(`1 ≤ k ≤ lam.cornerCount`) is nonzero in `EdgeParamField`. -/
theorem jackRatioFactor_ne_zero {μ lam : YoungDiagram}
    (hcard : μ.card + 1 = lam.card) (hle : μ ≤ lam)
    {k : ℕ} (hk : k ∈ Finset.Icc 1 (cornerCount lam)) :
    jackRatioFactor μ lam k ≠ 0 :=
  jackRatioFactorWith_ne_zero (fun _ _ h ↦ edgeParam_linear_ne_zero h)
    (removedCornerIdx_mem_Icc hcard hle) hk

/-- **Row and column hook-ratio cancellation (`maincopy.tex` line 508)**: for `μ ≤ lam` with
`μ.card + 1 = lam.card` and removed corner `c = removedCornerCell μ lam`,
$$\frac{w_{\mathrm{Jack}}(\lambda)}{w_{\mathrm{Jack}}(\mu)} =
  \frac{1}{u v}
  \prod_{\square \in \mathrm{Row}(c)} \frac{h^*_\mu(\square) h_*^\mu(\square)}
    {h^*_\lambda(\square) h_*^\lambda(\square)}
  \prod_{\square \in \mathrm{Col}(c)} \frac{h^*_\mu(\square) h_*^\mu(\square)}
    {h^*_\lambda(\square) h_*^\lambda(\square)}.$$ -/
theorem jackPlancherelMeasure_div_eq_row_col_prod {μ lam : YoungDiagram}
    (hcard : μ.card + 1 = lam.card) (hle : μ ≤ lam) :
    jackPlancherelMeasure lam / jackPlancherelMeasure μ =
      (edgeParamU * edgeParamV)⁻¹ *
        (∏ sq ∈ cornerRowLeft (removedCornerCell μ lam),
          (upperHookLength edgeParamU edgeParamV μ sq *
              lowerHookLength edgeParamU edgeParamV μ sq) /
            (upperHookLength edgeParamU edgeParamV lam sq *
              lowerHookLength edgeParamU edgeParamV lam sq)) *
        (∏ sq ∈ cornerColAbove (removedCornerCell μ lam),
          (upperHookLength edgeParamU edgeParamV μ sq *
              lowerHookLength edgeParamU edgeParamV μ sq) /
            (upperHookLength edgeParamU edgeParamV lam sq *
              lowerHookLength edgeParamU edgeParamV lam sq)) := by
  rw [jackPlancherelMeasure_def, jackPlancherelMeasure_def]
  exact jackPlancherelWeight_div_eq_row_col_prod
    (fun _ _ h ↦ edgeParam_linear_ne_zero h) hcard hle

/-- **Ratio of Jack–Plancherel measures**: for Young diagrams `μ` and `lam` such that
`μ.card + 1 = lam.card` and `μ ≤ lam`, with $m = \mathrm{cornerCount}(\lambda)$ non-artificial
inside corners,
$$\frac{w_{\mathrm{Jack}}(\lambda)}{w_{\mathrm{Jack}}(\mu)} = \prod_{k=1}^m A(k).$$ -/
theorem jackPlancherelMeasure_div_eq_prod {μ lam : YoungDiagram}
    (hcard : μ.card + 1 = lam.card) (hle : μ ≤ lam) :
    jackPlancherelMeasure lam / jackPlancherelMeasure μ =
      ∏ k ∈ Finset.Icc 1 (cornerCount lam), jackRatioFactor μ lam k := by
  rw [jackPlancherelMeasure_def, jackPlancherelMeasure_def,
    jackPlancherelWeight_div_eq_prod (fun _ _ h ↦ edgeParam_linear_ne_zero h) hcard hle]
  rfl

end JackRatio

end Papers.arxiv_2410_03912
