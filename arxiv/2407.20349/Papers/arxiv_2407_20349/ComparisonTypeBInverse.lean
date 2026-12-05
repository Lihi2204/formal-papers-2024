module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Misha Feigin, Leo Kaminski, Ian A. B.
   Strachan, "Legendre transforms for type $A_{n}$ and $B_{n}$ $\vee$-systems",
   arXiv:2407.20349v1, https://arxiv.org/abs/2407.20349, DOI:
   https://doi.org/10.1088/1751-8121/ad8cb3. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_20349.ComparisonTypeB

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Inverse Comparison from Type $BC_{n-1}$ Trigonometric to Type $B_n$ Rational WDVV Solutions

Formalization of the inverse comparison theorem (Theorem 5.3) in Section 5.2 of
Feigin--Kaminski--Strachan (`arXiv:2407.20349v1`), expressing a general
Alkadhem--Feigin type $BC_{n-1}$ trigonometric solution `bcTrigPotential` (`\eqref{eqn: AFBCn}`)
in terms of the Legendre-transformed type $B_n$ rational prepotential `bnRatLegendrePotential`
(`\eqref{eqn: Bn rat LT}`):
* reconstructed $B_n$ parameters `bc2bK0`, `bc2bK`, scale `bc2bR`, coordinate equivalence
  `bc2bCoord` / `bc2bCoordInv` / `bc2bLinearEquiv`, parameter sum `bc2b_paramSum_eq`, and
  nonvanishing lemmas `bc2bK0_ne_zero`, `bc2bK_gamma_ne_zero`, `bc2bK_ne_zero`, `bc2bR_ne_zero`;
* parameter and coordinate inversion (`b2bc_of_bc2b_params`, `b2bcCoord_bc2bCoord`);
* exact pointwise difference identity `bc2b_diff_eq_sum_cothPotential_sub`, open regularity
  domain `bc2bDomain` with witness `bcTrigWitness_mem_bc2bDomain`, and the inverse comparison
  theorem `bcTrig_to_bnRat_eq_mod_quadPoly`.

## Main declarations

* `Papers.arxiv_2407_20349.bc2bK0`, `Papers.arxiv_2407_20349.bc2bK0_ne_zero`,
  `Papers.arxiv_2407_20349.bc2bK`, `Papers.arxiv_2407_20349.bc2bK_gamma_ne_zero`,
  `Papers.arxiv_2407_20349.bc2bK_ne_zero`, `Papers.arxiv_2407_20349.bc2bR`,
  `Papers.arxiv_2407_20349.bc2bR_ne_zero`
* `Papers.arxiv_2407_20349.bc2bCoord`, `Papers.arxiv_2407_20349.bc2bCoordInv`,
  `Papers.arxiv_2407_20349.bc2bLinearEquiv`, `Papers.arxiv_2407_20349.bc2b_paramSum_eq`,
  `Papers.arxiv_2407_20349.b2bc_of_bc2b_params`, `Papers.arxiv_2407_20349.b2bcCoord_bc2bCoord`
* `Papers.arxiv_2407_20349.bc2b_diff_eq_sum_cothPotential_sub`,
  `Papers.arxiv_2407_20349.bc2bDomain`, `Papers.arxiv_2407_20349.isOpen_bc2bDomain`,
  `Papers.arxiv_2407_20349.bcTrigWitness_mem_bc2bDomain`,
  `Papers.arxiv_2407_20349.bc2bDomain_nonempty`,
  `Papers.arxiv_2407_20349.bcTrig_to_bnRat_eq_mod_quadPoly`

## Source correspondence

Corresponds to `main.tex` Section 5.2 (`\label{sn.Bnr2t}`,
lines 1171--1200): Theorem 5.3, `\eqref{eqn.BC2B.params}`,
`\eqref{eqn.BC2B.R}`, and $K = \frac{q - 2s}{q}$.

## Formalization notes

In `main.tex` Theorem 5.3 (`\label{thm: BC2B}`, line 1185),
the relation $\frac{\lambda}{R}\widehat{F}(\hat{x}) = \widetilde{F}(\xi)$ holds up to a
complex quadratic polynomial (from $f(-iz) - f(iz)$) on connected components of `bc2bDomain`,
and enforcing the standing $B_n$ nonvanishing assumption $k_0 \neq 0$ requires $r - 2q + 4s \neq 0$
(`bc2bK0_ne_zero`) in addition to $h \neq 0$ and $r + 8s + 2q(M - 2) \neq 0$. See
`SourceCounterexamples.lean` and `Papers/arxiv_2407_20349/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2407_20349

open Filter Matrix Set
open scoped ContDiff Topology

/-! ### Inverse Comparison $BC_d \to B_{d+1}$ -/

section BC2BComparison

variable {d : ℕ}

/-- Parameter $k_0 = \frac{r - 2q + 4s}{2q}$ (`\eqref{eqn.BC2B.params}`). -/
noncomputable def bc2bK0 (q r s : ℂ) : ℂ :=
  (r - 2 * q + 4 * s) / (2 * q)

/-- Definitional unfolding of `bc2bK0`. -/
theorem bc2bK0_def (q r s : ℂ) : bc2bK0 q r s = (r - 2 * q + 4 * s) / (2 * q) := by rfl

/-- Nonvanishing of `bc2bK0` when $q \neq 0$ and $r - 2q + 4s \neq 0$. -/
theorem bc2bK0_ne_zero {q r s : ℂ} (hq : q ≠ 0) (hrqs : r - 2 * q + 4 * s ≠ 0) :
    bc2bK0 q r s ≠ 0 :=
  div_ne_zero hrqs (mul_ne_zero two_ne_zero hq)

/-- Type $B_{d+1}$ multiplicity parameters $k_\alpha$ reconstructed from $(q, r, s, m)$
(`\eqref{eqn.BC2B.params}`). -/
noncomputable def bc2bK (q r s : ℂ) (m : Fin d → ℂ) (γ : Fin (d + 1)) : Fin (d + 1) → ℂ :=
  fun α ↦
    if hlt : (α : ℕ) < (γ : ℕ) then m ⟨(α : ℕ), by omega⟩
    else if hEq : α = γ then (2 * q * (2 - bcTrigParamSum m) - r - 8 * s) / (2 * q)
    else m ⟨(α : ℕ) - 1, by
      have hne : (α : ℕ) ≠ (γ : ℕ) := fun h ↦ hEq (Fin.ext h)
      omega⟩

/-- Definitional unfolding of `bc2bK`. -/
theorem bc2bK_def (q r s : ℂ) (m : Fin d → ℂ) (γ : Fin (d + 1)) :
    bc2bK q r s m γ = fun α : Fin (d + 1) ↦
      if hlt : (α : ℕ) < (γ : ℕ) then m ⟨(α : ℕ), by omega⟩
      else if hEq : α = γ then (2 * q * (2 - bcTrigParamSum m) - r - 8 * s) / (2 * q)
      else m ⟨(α : ℕ) - 1, by
        have hne : (α : ℕ) ≠ (γ : ℕ) := fun h ↦ hEq (Fin.ext h)
        omega⟩ := by rfl

/-- Evaluation of `bc2bK` at the distinguished index `γ`. -/
@[simp, grind =]
theorem bc2bK_gamma (q r s : ℂ) (m : Fin d → ℂ) (γ : Fin (d + 1)) :
    bc2bK q r s m γ γ = (2 * q * (2 - bcTrigParamSum m) - r - 8 * s) / (2 * q) := by
  simp [bc2bK_def]

/-- Evaluation of `bc2bK` at `γ.succAbove α`. -/
@[simp, grind =]
theorem bc2bK_succAbove (q r s : ℂ) (m : Fin d → ℂ) (γ : Fin (d + 1)) (α : Fin d) :
    bc2bK q r s m γ (γ.succAbove α) = m α := by
  rw [bc2bK_def]; dsimp only
  by_cases h : (α : ℕ) < (γ : ℕ)
  · have hlt : ((γ.succAbove α : Fin (d + 1)) : ℕ) < (γ : ℕ) := by
      rw [Fin.succAbove_of_castSucc_lt _ _ h]; exact h
    simp only [hlt, ↓reduceDIte]; congr 1; ext; simp [Fin.succAbove_of_castSucc_lt _ _ h]
  · have hle : γ ≤ α.castSucc := Fin.le_def.mpr (Nat.le_of_not_lt h)
    have hgt : ¬(((γ.succAbove α : Fin (d + 1)) : ℕ) < (γ : ℕ)) := by
      rw [Fin.succAbove_of_le_castSucc _ _ hle]; simp only [Fin.val_succ]; omega
    simp only [hgt, ↓reduceDIte, γ.succAbove_ne α]
    congr 1; ext; simp [Fin.succAbove_of_le_castSucc _ _ hle]

/-- Scale parameter $R = -\frac{(r + 8s + 2q(M - 2))^2}{2 q (q - 2s)^2}$
(`\eqref{eqn.BC2B.R}`). -/
noncomputable def bc2bR (q r s : ℂ) (m : Fin d → ℂ) : ℂ :=
  -(r + 8 * s + 2 * q * (bcTrigParamSum m - 2)) ^ 2 / (2 * q * (q - 2 * s) ^ 2)

/-- Definitional unfolding of `bc2bR`. -/
theorem bc2bR_def (q r s : ℂ) (m : Fin d → ℂ) :
    bc2bR q r s m =
      -(r + 8 * s + 2 * q * (bcTrigParamSum m - 2)) ^ 2 / (2 * q * (q - 2 * s) ^ 2) := by rfl

/-- Linear coordinate transformation $\xi \mapsto \hat{x}$ from $BC_d$ trigonometric coordinates
to $B_{d+1}$ Legendre coordinates. -/
noncomputable def bc2bCoord (q r s lam : ℂ) (m : Fin d → ℂ) (γ : Fin (d + 1))
    (ξ : Fin (d + 1) → ℂ) : Fin (d + 1) → ℂ :=
  fun α ↦
    if hlt : (α : ℕ) < (γ : ℕ) then
      (Complex.I * (r + 8 * s + 2 * q * (bcTrigParamSum m - 2)) / (2 * (q - 2 * s))) *
        ξ ⟨(α : ℕ) + 1, by omega⟩
    else if α = γ then
      (bcTrigH q r s m / (lam * (q - 2 * s))) * ξ 0
    else
      (Complex.I * (r + 8 * s + 2 * q * (bcTrigParamSum m - 2)) / (2 * (q - 2 * s))) * ξ α

/-- Definitional unfolding of `bc2bCoord`. -/
theorem bc2bCoord_def (q r s lam : ℂ) (m : Fin d → ℂ) (γ : Fin (d + 1))
    (ξ : Fin (d + 1) → ℂ) :
    bc2bCoord q r s lam m γ ξ = fun α : Fin (d + 1) ↦
      if hlt : (α : ℕ) < (γ : ℕ) then
        (Complex.I * (r + 8 * s + 2 * q * (bcTrigParamSum m - 2)) / (2 * (q - 2 * s))) *
          ξ ⟨(α : ℕ) + 1, by omega⟩
      else if α = γ then (bcTrigH q r s m / (lam * (q - 2 * s))) * ξ 0
      else (Complex.I * (r + 8 * s + 2 * q * (bcTrigParamSum m - 2)) / (2 * (q - 2 * s))) *
        ξ α := by rfl

/-- Evaluation of `bc2bCoord` at the distinguished index `γ`. -/
@[simp, grind =]
theorem bc2bCoord_gamma (q r s lam : ℂ) (m : Fin d → ℂ) (γ : Fin (d + 1))
    (ξ : Fin (d + 1) → ℂ) :
    bc2bCoord q r s lam m γ ξ γ = (bcTrigH q r s m / (lam * (q - 2 * s))) * ξ 0 := by
  simp [bc2bCoord_def]

/-- Evaluation of `bc2bCoord` at `γ.succAbove α`. -/
@[simp, grind =]
theorem bc2bCoord_succAbove (q r s lam : ℂ) (m : Fin d → ℂ) (γ : Fin (d + 1))
    (ξ : Fin (d + 1) → ℂ) (α : Fin d) :
    bc2bCoord q r s lam m γ ξ (γ.succAbove α) =
      (Complex.I * (r + 8 * s + 2 * q * (bcTrigParamSum m - 2)) / (2 * (q - 2 * s))) *
        ξ α.succ := by
  rw [bc2bCoord_def]; dsimp only
  by_cases h : (α : ℕ) < (γ : ℕ)
  · have hlt : ((γ.succAbove α : Fin (d + 1)) : ℕ) < (γ : ℕ) := by
      rw [Fin.succAbove_of_castSucc_lt _ _ h]; exact h
    simp only [hlt, ↓reduceDIte]; congr 2; ext; simp [Fin.succAbove_of_castSucc_lt _ _ h]
  · have hle : γ ≤ α.castSucc := Fin.le_def.mpr (Nat.le_of_not_lt h)
    have hgt : ¬(((γ.succAbove α : Fin (d + 1)) : ℕ) < (γ : ℕ)) := by
      rw [Fin.succAbove_of_le_castSucc _ _ hle]; simp only [Fin.val_succ]; omega
    simp only [hgt, ↓reduceDIte, γ.succAbove_ne α, ↓reduceIte]
    congr 2; ext; simp [Fin.succAbove_of_le_castSucc _ _ hle]

/-- Inverse linear coordinate transformation $\hat{x} \mapsto \xi$ for `bc2bCoord`. -/
noncomputable def bc2bCoordInv (q r s lam : ℂ) (m : Fin d → ℂ) (γ : Fin (d + 1))
    (hx : Fin (d + 1) → ℂ) : Fin (d + 1) → ℂ :=
  Fin.cases ((lam * (q - 2 * s) / bcTrigH q r s m) * hx γ)
    (fun α ↦ (-2 * Complex.I * (q - 2 * s) / (r + 8 * s + 2 * q * (bcTrigParamSum m - 2))) *
      hx (γ.succAbove α))

/-- Definitional unfolding of `bc2bCoordInv`. -/
theorem bc2bCoordInv_def (q r s lam : ℂ) (m : Fin d → ℂ) (γ : Fin (d + 1))
    (hx : Fin (d + 1) → ℂ) :
    bc2bCoordInv q r s lam m γ hx =
      Fin.cases ((lam * (q - 2 * s) / bcTrigH q r s m) * hx γ)
        (fun α ↦ (-2 * Complex.I * (q - 2 * s) / (r + 8 * s + 2 * q * (bcTrigParamSum m - 2))) *
          hx (γ.succAbove α)) := by rfl

/-- Zero-coordinate evaluation of `bc2bCoordInv`. -/
@[simp, grind =]
theorem bc2bCoordInv_zero (q r s lam : ℂ) (m : Fin d → ℂ) (γ : Fin (d + 1))
    (hx : Fin (d + 1) → ℂ) :
    bc2bCoordInv q r s lam m γ hx 0 = (lam * (q - 2 * s) / bcTrigH q r s m) * hx γ := by rfl

/-- Successor-coordinate evaluation of `bc2bCoordInv`. -/
@[simp, grind =]
theorem bc2bCoordInv_succ (q r s lam : ℂ) (m : Fin d → ℂ) (γ : Fin (d + 1))
    (hx : Fin (d + 1) → ℂ) (α : Fin d) :
    bc2bCoordInv q r s lam m γ hx α.succ =
      (-2 * Complex.I * (q - 2 * s) / (r + 8 * s + 2 * q * (bcTrigParamSum m - 2))) *
        hx (γ.succAbove α) := by rfl

/-- Left inverse identity `bc2bCoordInv q r s lam m γ (bc2bCoord q r s lam m γ ξ) = ξ`. -/
theorem bc2bCoordInv_bc2bCoord {q r s lam : ℂ} {m : Fin d → ℂ} {γ : Fin (d + 1)}
    (hD : r + 8 * s + 2 * q * (bcTrigParamSum m - 2) ≠ 0) (hqs : q - 2 * s ≠ 0)
    (hh : bcTrigH q r s m ≠ 0) (hlam : lam ≠ 0) (ξ : Fin (d + 1) → ℂ) :
    bc2bCoordInv q r s lam m γ (bc2bCoord q r s lam m γ ξ) = ξ := by
  ext α; refine Fin.cases ?_ (fun i ↦ ?_) α
  · rw [bc2bCoordInv_zero, bc2bCoord_gamma, ← mul_assoc]
    have hcoeff : (lam * (q - 2 * s) / bcTrigH q r s m) *
        (bcTrigH q r s m / (lam * (q - 2 * s))) = 1 := by
      rw [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero hh (mul_ne_zero hlam hqs))]
      ring
    rw [hcoeff, one_mul]
  · rw [bc2bCoordInv_succ, bc2bCoord_succAbove, ← mul_assoc]
    have hcoeff : (-2 * Complex.I * (q - 2 * s) / (r + 8 * s + 2 * q * (bcTrigParamSum m - 2))) *
        (Complex.I * (r + 8 * s + 2 * q * (bcTrigParamSum m - 2)) / (2 * (q - 2 * s))) = 1 := by
      rw [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero hD (mul_ne_zero two_ne_zero hqs))]
      calc (-2 * Complex.I * (q - 2 * s)) *
            (Complex.I * (r + 8 * s + 2 * q * (bcTrigParamSum m - 2)))
          = -2 * (Complex.I * Complex.I) * (q - 2 * s) *
              (r + 8 * s + 2 * q * (bcTrigParamSum m - 2)) := by ring
        _ = -2 * (-1) * (q - 2 * s) *
              (r + 8 * s + 2 * q * (bcTrigParamSum m - 2)) := by rw [Complex.I_mul_I]
        _ = (r + 8 * s + 2 * q * (bcTrigParamSum m - 2)) * (2 * (q - 2 * s)) := by ring
    rw [hcoeff, one_mul]

/-- Right inverse identity `bc2bCoord q r s lam m γ (bc2bCoordInv q r s lam m γ hx) = hx`. -/
theorem bc2bCoord_bc2bCoordInv {q r s lam : ℂ} {m : Fin d → ℂ} {γ : Fin (d + 1)}
    (hD : r + 8 * s + 2 * q * (bcTrigParamSum m - 2) ≠ 0) (hqs : q - 2 * s ≠ 0)
    (hh : bcTrigH q r s m ≠ 0) (hlam : lam ≠ 0) (hx : Fin (d + 1) → ℂ) :
    bc2bCoord q r s lam m γ (bc2bCoordInv q r s lam m γ hx) = hx := by
  ext α; by_cases hα : α = γ
  · subst hα; rw [bc2bCoord_gamma, bc2bCoordInv_zero, ← mul_assoc]
    have hcoeff : (bcTrigH q r s m / (lam * (q - 2 * s))) *
        (lam * (q - 2 * s) / bcTrigH q r s m) = 1 := by
      rw [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero hlam hqs) hh)]
      ring
    rw [hcoeff, one_mul]
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hα
    rw [bc2bCoord_succAbove, bc2bCoordInv_succ, ← mul_assoc]
    have hcoeff : (Complex.I * (r + 8 * s + 2 * q * (bcTrigParamSum m - 2)) / (2 * (q - 2 * s))) *
        (-2 * Complex.I * (q - 2 * s) / (r + 8 * s + 2 * q * (bcTrigParamSum m - 2))) = 1 := by
      rw [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero two_ne_zero hqs) hD)]
      calc (Complex.I * (r + 8 * s + 2 * q * (bcTrigParamSum m - 2))) *
            (-2 * Complex.I * (q - 2 * s))
          = -2 * (Complex.I * Complex.I) * (q - 2 * s) *
              (r + 8 * s + 2 * q * (bcTrigParamSum m - 2)) := by ring
        _ = -2 * (-1) * (q - 2 * s) *
              (r + 8 * s + 2 * q * (bcTrigParamSum m - 2)) := by rw [Complex.I_mul_I]
        _ = (2 * (q - 2 * s)) * (r + 8 * s + 2 * q * (bcTrigParamSum m - 2)) := by ring
    rw [hcoeff, one_mul]

/-- The coordinate change `bc2bCoord q r s lam m γ` packaged as a `ℂ`-linear equivalence. -/
noncomputable def bc2bLinearEquiv {q r s lam : ℂ} {m : Fin d → ℂ} {γ : Fin (d + 1)}
    (hD : r + 8 * s + 2 * q * (bcTrigParamSum m - 2) ≠ 0) (hqs : q - 2 * s ≠ 0)
    (hh : bcTrigH q r s m ≠ 0) (hlam : lam ≠ 0) :
    (Fin (d + 1) → ℂ) ≃ₗ[ℂ] (Fin (d + 1) → ℂ) where
  toFun := bc2bCoord q r s lam m γ
  map_add' u v := by
    ext α; by_cases hα : α = γ
    · subst hα; simp; ring
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hα; simp; ring
  map_smul' c u := by
    ext α; by_cases hα : α = γ
    · subst hα; simp; ring
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hα; simp; ring
  invFun := bc2bCoordInv q r s lam m γ
  left_inv := bc2bCoordInv_bc2bCoord hD hqs hh hlam
  right_inv := bc2bCoord_bc2bCoordInv hD hqs hh hlam

/-- Forward evaluation of `bc2bLinearEquiv`. -/
@[simp, grind =]
theorem bc2bLinearEquiv_apply {q r s lam : ℂ} {m : Fin d → ℂ} {γ : Fin (d + 1)}
    (hD : r + 8 * s + 2 * q * (bcTrigParamSum m - 2) ≠ 0) (hqs : q - 2 * s ≠ 0)
    (hh : bcTrigH q r s m ≠ 0) (hlam : lam ≠ 0) (ξ : Fin (d + 1) → ℂ) :
    bc2bLinearEquiv (γ := γ) hD hqs hh hlam ξ = bc2bCoord q r s lam m γ ξ := by rfl

/-- Inverse evaluation of `bc2bLinearEquiv`. -/
@[simp, grind =]
theorem bc2bLinearEquiv_symm_apply {q r s lam : ℂ} {m : Fin d → ℂ} {γ : Fin (d + 1)}
    (hD : r + 8 * s + 2 * q * (bcTrigParamSum m - 2) ≠ 0) (hqs : q - 2 * s ≠ 0)
    (hh : bcTrigH q r s m ≠ 0) (hlam : lam ≠ 0) (hx : Fin (d + 1) → ℂ) :
    (bc2bLinearEquiv (γ := γ) hD hqs hh hlam).symm hx = bc2bCoordInv q r s lam m γ hx := by rfl

/-- Parameter sum identity $K = k_0 + k_\gamma + M = \frac{q - 2s}{q}$. -/
theorem bc2b_paramSum_eq {q : ℂ} (hq : q ≠ 0) (r s : ℂ) (m : Fin d → ℂ) (γ : Fin (d + 1)) :
    bnRatParamSum (bc2bK0 q r s) (bc2bK q r s m γ) = (q - 2 * s) / q := by
  rw [bnRatParamSum_def, bc2bK0_def, Fin.sum_univ_succAbove _ γ, bc2bK_gamma]
  simp only [bc2bK_succAbove, ← bcTrigParamSum_def]; field_simp [hq]; ring

/-- Nonvanishing of `bc2bK q r s m γ γ` when $q \neq 0$ and $r + 8s + 2q(M - 2) \neq 0$. -/
theorem bc2bK_gamma_ne_zero {q r s : ℂ} {m : Fin d → ℂ} (hq : q ≠ 0)
    (hD : r + 8 * s + 2 * q * (bcTrigParamSum m - 2) ≠ 0) (γ : Fin (d + 1)) :
    bc2bK q r s m γ γ ≠ 0 := by
  rw [bc2bK_gamma, show 2 * q * (2 - bcTrigParamSum m) - r - 8 * s =
      -(r + 8 * s + 2 * q * (bcTrigParamSum m - 2)) by ring]
  exact div_ne_zero (neg_ne_zero.mpr hD) (mul_ne_zero two_ne_zero hq)

/-- Nonvanishing of every entry of `bc2bK q r s m γ` when `∀ i, m i ≠ 0`, $q \neq 0$, and
$r + 8s + 2q(M - 2) \neq 0$. -/
theorem bc2bK_ne_zero {q r s : ℂ} {m : Fin d → ℂ} (hm : ∀ i, m i ≠ 0) (hq : q ≠ 0)
    (hD : r + 8 * s + 2 * q * (bcTrigParamSum m - 2) ≠ 0) (γ α : Fin (d + 1)) :
    bc2bK q r s m γ α ≠ 0 := by
  by_cases hα : α = γ
  · subst hα; exact bc2bK_gamma_ne_zero hq hD α
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hα; rw [bc2bK_succAbove]; exact hm i

/-- Nonvanishing of `bc2bR q r s m` when $q \neq 0$, $q \neq 2s$, and $r + 8s + 2q(M - 2) \neq 0$.
-/
theorem bc2bR_ne_zero {q r s : ℂ} {m : Fin d → ℂ} (hq : q ≠ 0) (hqs : q - 2 * s ≠ 0)
    (hD : r + 8 * s + 2 * q * (bcTrigParamSum m - 2) ≠ 0) : bc2bR q r s m ≠ 0 := by
  rw [bc2bR_def]
  exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hD))
    (mul_ne_zero (mul_ne_zero two_ne_zero hq) (pow_ne_zero 2 hqs))

/-- Parameter-inversion identities showing that `b2bc*` recovers $(q, r, s, m, \lambda)$ from
`bc2b*`. -/
theorem b2bc_of_bc2b_params {q r s lam : ℂ} {m : Fin d → ℂ} (hq : q ≠ 0) (hqs : q - 2 * s ≠ 0)
    (hD : r + 8 * s + 2 * q * (bcTrigParamSum m - 2) ≠ 0) (hh : bcTrigH q r s m ≠ 0)
    (γ : Fin (d + 1)) :
    let k0 := bc2bK0 q r s
    let k := bc2bK q r s m γ
    let R := bc2bR q r s m
    let σ0 := lam * (q - 2 * s) / bcTrigH q r s m
    b2bcQ k0 k γ R = q ∧
      b2bcRParam k0 k γ R = r ∧
      b2bcS k0 k γ R = s ∧
      b2bcM k γ = m ∧
      b2bcLambda k0 k γ σ0 = lam := by
  intro k0 k R σ0
  have hK := bc2b_paramSum_eq hq r s m γ
  have hqs2 : q - s * 2 ≠ 0 := by convert hqs using 1; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [k, R]
    rw [b2bcQ_def, hK, bc2bK_gamma, bc2bR_def]; field_simp [hq, hqs, hqs2, hD]; ring
  · dsimp only [k0, k, R]
    rw [b2bcRParam_def, hK, bc2bK_gamma, bc2bK0_def, bc2bR_def]
    field_simp [hq, hqs, hqs2, hD]; ring
  · dsimp only [k, R]
    rw [b2bcS_def, hK, bc2bK_gamma, bc2bR_def]; field_simp [hq, hqs, hqs2, hD]; ring
  · ext i; simp [b2bcM_apply, k]
  · dsimp only [k, σ0]
    rw [b2bcLambda_def, hK, bc2bK_gamma, bcTrigH_def]
    have hh' : bcTrigH q r s m ≠ 0 := hh
    rw [bcTrigH_def] at hh'
    have hnum : (q - 2 * s) / q - (2 * q * (2 - bcTrigParamSum m) - r - 8 * s) / (2 * q) =
        bcTrigH q r s m / (2 * q) := by
      rw [bcTrigH_def]; field_simp [hq]; ring
    rw [← bcTrigH_def]
    rw [hnum]
    have hdiv : 2 * (bcTrigH q r s m / (2 * q)) / ((q - 2 * s) / q) =
        bcTrigH q r s m / (q - 2 * s) := by
      rw [div_eq_div_iff (div_ne_zero hqs hq) hqs]
      field_simp [hq]
    rw [hdiv, div_mul_div_comm, div_eq_iff (mul_ne_zero hqs hh)]
    ring

/-- Coordinate-inversion identity: `b2bcCoord` composed with `bc2bCoord` is the identity. -/
theorem b2bcCoord_bc2bCoord {q r s lam : ℂ} {m : Fin d → ℂ} (hq : q ≠ 0) (hqs : q - 2 * s ≠ 0)
    (hD : r + 8 * s + 2 * q * (bcTrigParamSum m - 2) ≠ 0) (hh : bcTrigH q r s m ≠ 0)
    (hlam : lam ≠ 0) (γ : Fin (d + 1)) (ξ : Fin (d + 1) → ℂ) :
    b2bcCoord (bc2bK0 q r s) (bc2bK q r s m γ) γ (lam * (q - 2 * s) / bcTrigH q r s m)
      (bc2bCoord q r s lam m γ ξ) = ξ := by
  have hK := bc2b_paramSum_eq hq r s m γ
  ext α; refine Fin.cases ?_ (fun i ↦ ?_) α
  · rw [b2bcCoord_zero, bc2bCoord_gamma, ← mul_assoc]
    have hcoeff : (lam * (q - 2 * s) / bcTrigH q r s m) *
        (bcTrigH q r s m / (lam * (q - 2 * s))) = 1 := by
      rw [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero hh (mul_ne_zero hlam hqs))]
      ring
    rw [hcoeff, one_mul]
  · rw [b2bcCoord_succ, bc2bCoord_succAbove, hK, bc2bK_gamma, ← mul_assoc]
    have hkγ := bc2bK_gamma_ne_zero hq hD γ
    rw [bc2bK_gamma] at hkγ
    have hcoeff : (Complex.I * ((q - 2 * s) / q) /
          ((2 * q * (2 - bcTrigParamSum m) - r - 8 * s) / (2 * q))) *
        (Complex.I * (r + 8 * s + 2 * q * (bcTrigParamSum m - 2)) / (2 * (q - 2 * s))) = 1 := by
      rw [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero hkγ (mul_ne_zero two_ne_zero hqs))]
      calc (Complex.I * ((q - 2 * s) / q)) *
            (Complex.I * (r + 8 * s + 2 * q * (bcTrigParamSum m - 2)))
          = (Complex.I * Complex.I) * ((q - 2 * s) *
              (r + 8 * s + 2 * q * (bcTrigParamSum m - 2))) / q := by ring
        _ = (-1) * ((q - 2 * s) * (r + 8 * s + 2 * q * (bcTrigParamSum m - 2))) / q := by
            rw [Complex.I_mul_I]
        _ = ((2 * q * (2 - bcTrigParamSum m) - r - 8 * s) / (2 * q)) * (2 * (q - 2 * s)) := by
            rw [div_mul_eq_mul_div, div_eq_div_iff hq (mul_ne_zero two_ne_zero hq)]
            ring
    rw [hcoeff, one_mul]

private lemma bc2b_sigma0_sq {q r s lam : ℂ} {m : Fin d → ℂ} (hq : q ≠ 0) (hqs : q - 2 * s ≠ 0)
    (hD : r + 8 * s + 2 * q * (bcTrigParamSum m - 2) ≠ 0) (hh : bcTrigH q r s m ≠ 0)
    (hlam_sq : lam ^ 2 = 2 * bcTrigH q r s m ^ 3 /
      (q * (r + 8 * s + 2 * q * (bcTrigParamSum m - 2)))) (γ : Fin (d + 1)) :
    (lam * (q - 2 * s) / bcTrigH q r s m) ^ 2 =
      4 * bc2bK q r s m γ γ *
        (bnRatParamSum (bc2bK0 q r s) (bc2bK q r s m γ) - bc2bK q r s m γ γ) /
        bc2bR q r s m := by
  have hkγ : bc2bK q r s m γ γ =
      -(r + 8 * s + 2 * q * (bcTrigParamSum m - 2)) / (2 * q) := by
    rw [bc2bK_gamma]; ring
  have hKdiff : bnRatParamSum (bc2bK0 q r s) (bc2bK q r s m γ) - bc2bK q r s m γ γ =
      bcTrigH q r s m / (2 * q) := by
    rw [bc2b_paramSum_eq hq r s m γ, bc2bK_gamma, bcTrigH_def,
      div_sub_div _ _ hq (mul_ne_zero two_ne_zero hq),
      div_eq_div_iff (mul_ne_zero hq (mul_ne_zero two_ne_zero hq)) (mul_ne_zero two_ne_zero hq)]
    ring
  rw [hKdiff, hkγ, bc2bR_def, div_pow, mul_pow, hlam_sq]
  set H := bcTrigH q r s m
  set D := r + 8 * s + 2 * q * (bcTrigParamSum m - 2)
  set Q := q - 2 * s
  have hL : (2 * H ^ 3 / (q * D) * Q ^ 2) / H ^ 2 = 2 * H * Q ^ 2 / (q * D) := by
    rw [div_mul_eq_mul_div, div_div, div_eq_div_iff
      (mul_ne_zero (mul_ne_zero hq hD) (pow_ne_zero 2 hh)) (mul_ne_zero hq hD)]
    ring
  have hR : 4 * (-D / (2 * q)) * (H / (2 * q)) / (-(D ^ 2) / (2 * q * Q ^ 2)) =
      2 * H * Q ^ 2 / (q * D) := by
    rw [div_eq_div_iff (div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hD))
      (mul_ne_zero (mul_ne_zero two_ne_zero hq) (pow_ne_zero 2 hqs))) (mul_ne_zero hq hD)]
    have hmul : 4 * (-D / (2 * q)) * (H / (2 * q)) * (q * D) = -H * D ^ 2 / q := by
      field_simp [hq]; ring
    have hmul2 : 2 * H * Q ^ 2 * (-(D ^ 2) / (2 * q * Q ^ 2)) = -H * D ^ 2 / q := by
      field_simp [hq, hqs]
    rw [hmul, hmul2]
  rw [hL, hR]

private lemma bc2b_lam_ne_zero {q r s lam : ℂ} {m : Fin d → ℂ} (hq : q ≠ 0)
    (hD : r + 8 * s + 2 * q * (bcTrigParamSum m - 2) ≠ 0) (hh : bcTrigH q r s m ≠ 0)
    (hlam_sq : lam ^ 2 = 2 * bcTrigH q r s m ^ 3 /
      (q * (r + 8 * s + 2 * q * (bcTrigParamSum m - 2)))) : lam ≠ 0 := by
  intro h0; rw [h0, zero_pow two_ne_zero] at hlam_sq
  exact (div_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 3 hh)) (mul_ne_zero hq hD))
    hlam_sq.symm

/-- Exact pointwise difference formula for the inverse comparison:
for all $\xi \in \mathbb{C}^{d+1}$, $\frac{\lambda}{R}\widehat{F}(\hat{x}) - \widetilde{F}(\xi)$
is an explicit finite linear combination of $f(-iz) - f(iz)$ terms. -/
theorem bc2b_diff_eq_sum_cothPotential_sub {q r s lam : ℂ} {m : Fin d → ℂ} (hq : q ≠ 0)
    (hqs : q - 2 * s ≠ 0) (hD : r + 8 * s + 2 * q * (bcTrigParamSum m - 2) ≠ 0)
    (hh : bcTrigH q r s m ≠ 0)
    (hlam_sq : lam ^ 2 = 2 * bcTrigH q r s m ^ 3 /
      (q * (r + 8 * s + 2 * q * (bcTrigParamSum m - 2))))
    (γ : Fin (d + 1)) (ξ : Fin (d + 1) → ℂ) :
    (lam / bc2bR q r s m) *
        bnRatLegendrePotential (bc2bK0 q r s) (bc2bK q r s m γ) γ (bc2bCoord q r s lam m γ ξ) -
      bcTrigPotential q r s lam m ξ =
      (∑ i : Fin d, lam * r * m i *
          (Complex.cothPotential (-Complex.I * ξ i.succ) -
            Complex.cothPotential (Complex.I * ξ i.succ))) +
        (∑ i : Fin d, lam * (s * m i + (1 / 2 : ℂ) * q * m i * (m i - 1)) *
          (Complex.cothPotential (-Complex.I * (2 * ξ i.succ)) -
            Complex.cothPotential (Complex.I * (2 * ξ i.succ)))) +
        ∑ i : Fin d, ∑ j : Fin d, if i < j then
          lam * q * m i * m j *
            ((Complex.cothPotential (-Complex.I * (ξ i.succ + ξ j.succ)) -
                Complex.cothPotential (Complex.I * (ξ i.succ + ξ j.succ))) +
              (Complex.cothPotential (-Complex.I * (ξ i.succ - ξ j.succ)) -
                Complex.cothPotential (Complex.I * (ξ i.succ - ξ j.succ))))
        else 0 := by
  have hlam : lam ≠ 0 := bc2b_lam_ne_zero hq hD hh hlam_sq
  have hkγ : bc2bK q r s m γ γ ≠ 0 := bc2bK_gamma_ne_zero hq hD γ
  have hK_eq := bc2b_paramSum_eq hq r s m γ
  have hqs2 : q - s * 2 ≠ 0 := by convert hqs using 1; ring
  have hK : bnRatParamSum (bc2bK0 q r s) (bc2bK q r s m γ) ≠ 0 := by
    rw [hK_eq]; exact div_ne_zero hqs hq
  have hKγ : bnRatParamSum (bc2bK0 q r s) (bc2bK q r s m γ) ≠ bc2bK q r s m γ γ := by
    rw [hK_eq, bc2bK_gamma]; intro heq
    have h0 : bcTrigH q r s m = 0 := by
      rw [bcTrigH_def]
      have h1 := congrArg (· * (2 * q)) heq
      have h2 : (q - 2 * s) / q * (2 * q) = 2 * (q - 2 * s) := by field_simp [hq]
      have h3 : (2 * q * (2 - bcTrigParamSum m) - r - 8 * s) / (2 * q) * (2 * q) =
          2 * q * (2 - bcTrigParamSum m) - r - 8 * s := by field_simp [hq]
      rw [h2, h3] at h1; linear_combination h1
    exact hh h0
  have hR : bc2bR q r s m ≠ 0 := bc2bR_ne_zero hq hqs hD
  have hσ := bc2b_sigma0_sq hq hqs hD hh hlam_sq γ
  obtain ⟨hq', hr', hs', hm', hlam'⟩ := b2bc_of_bc2b_params hq hqs hD hh γ (lam := lam)
  have hdiff := b2bc_diff_eq_sum_cothPotential_sub hkγ hK hKγ hR hσ (bc2bCoord q r s lam m γ ξ)
  dsimp only at hdiff
  rw [hq', hr', hs', hm', hlam', b2bcCoord_bc2bCoord hq hqs hD hh hlam γ ξ] at hdiff
  have harg : ∀ i : Fin d,
      bnRatParamSum (bc2bK0 q r s) (bc2bK q r s m γ) / bc2bK q r s m γ γ *
        bc2bCoord q r s lam m γ ξ (γ.succAbove i) = -Complex.I * ξ i.succ := fun i ↦ by
    rw [hK_eq, bc2bK_gamma, bc2bCoord_succAbove, ← mul_assoc]
    have hcoeff : ((q - 2 * s) / q / ((2 * q * (2 - bcTrigParamSum m) - r - 8 * s) / (2 * q))) *
        (Complex.I * (r + 8 * s + 2 * q * (bcTrigParamSum m - 2)) / (2 * (q - 2 * s))) =
        -Complex.I := by
      have hkγ' : (2 * q * (2 - bcTrigParamSum m) - r - 8 * s) / (2 * q) ≠ 0 := by
        simpa [bc2bK_gamma] using hkγ
      rw [div_mul_div_comm, div_eq_iff (mul_ne_zero hkγ' (mul_ne_zero two_ne_zero hqs))]
      have hkγ_eq : (2 * q * (2 - bcTrigParamSum m) - r - 8 * s) / (2 * q) =
          -(r + 8 * s + 2 * q * (bcTrigParamSum m - 2)) / (2 * q) := by ring
      rw [hkγ_eq, div_mul_eq_mul_div, div_eq_iff hq]
      field_simp [hq]
    rw [hcoeff]
  have hc1 : ∀ i : Fin d, -(lam / bc2bR q r s m) *
      (4 * m i * bc2bK q r s m γ γ ^ 2 *
        (bc2bK0 q r s + bnRatParamSum (bc2bK0 q r s) (bc2bK q r s m γ)) /
        bnRatParamSum (bc2bK0 q r s) (bc2bK q r s m γ) ^ 2) = lam * r * m i := fun i ↦ by
    rw [hK_eq, bc2bK_gamma, bc2bK0_def, bc2bR_def]; field_simp [hq, hqs, hqs2, hD]; ring
  have hc2 : ∀ i : Fin d, -(lam / bc2bR q r s m) *
      (m i * bc2bK q r s m γ γ ^ 2 *
        (m i - bnRatParamSum (bc2bK0 q r s) (bc2bK q r s m γ)) /
        bnRatParamSum (bc2bK0 q r s) (bc2bK q r s m γ) ^ 2) =
      lam * (s * m i + (1 / 2 : ℂ) * q * m i * (m i - 1)) := fun i ↦ by
    rw [hK_eq, bc2bK_gamma, bc2bR_def]; field_simp [hq, hqs, hqs2, hD]; ring
  have hc3 : ∀ i j : Fin d, -(lam / bc2bR q r s m) *
      (2 * m i * m j * bc2bK q r s m γ γ ^ 2 /
        bnRatParamSum (bc2bK0 q r s) (bc2bK q r s m γ) ^ 2) = lam * q * m i * m j := fun i j ↦ by
    rw [hK_eq, bc2bK_gamma, bc2bR_def]; field_simp [hq, hqs, hqs2, hD]; ring
  have hmul := congrArg (-(lam / bc2bR q r s m) * ·) hdiff
  have hlhs : -(lam / bc2bR q r s m) * ((bc2bR q r s m / lam) * bcTrigPotential q r s lam m ξ -
      bnRatLegendrePotential (bc2bK0 q r s) (bc2bK q r s m γ) γ (bc2bCoord q r s lam m γ ξ)) =
      (lam / bc2bR q r s m) *
        bnRatLegendrePotential (bc2bK0 q r s) (bc2bK q r s m γ) γ (bc2bCoord q r s lam m γ ξ) -
      bcTrigPotential q r s lam m ξ := by
    field_simp [hR, hlam]; ring
  rw [hlhs, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum] at hmul
  rw [hmul]; congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, hc1 i, harg i, neg_mul, neg_neg]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, hc2 i,
        show 2 * bnRatParamSum (bc2bK0 q r s) (bc2bK q r s m γ) / bc2bK q r s m γ γ *
            bc2bCoord q r s lam m γ ξ (γ.succAbove i) =
          2 * (bnRatParamSum (bc2bK0 q r s) (bc2bK q r s m γ) / bc2bK q r s m γ γ *
            bc2bCoord q r s lam m γ ξ (γ.succAbove i)) by ring, harg i,
        show 2 * (-Complex.I * ξ i.succ) = -Complex.I * (2 * ξ i.succ) by ring,
        show -(-Complex.I * (2 * ξ i.succ)) = Complex.I * (2 * ξ i.succ) by ring]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hij
    · have harg_add : bnRatParamSum (bc2bK0 q r s) (bc2bK q r s m γ) / bc2bK q r s m γ γ *
          (bc2bCoord q r s lam m γ ξ (γ.succAbove i) +
            bc2bCoord q r s lam m γ ξ (γ.succAbove j)) =
          -Complex.I * (ξ i.succ + ξ j.succ) := by
        rw [mul_add, harg i, harg j]; ring
      have harg_sub : bnRatParamSum (bc2bK0 q r s) (bc2bK q r s m γ) / bc2bK q r s m γ γ *
          (bc2bCoord q r s lam m γ ξ (γ.succAbove i) -
            bc2bCoord q r s lam m γ ξ (γ.succAbove j)) =
          -Complex.I * (ξ i.succ - ξ j.succ) := by
        rw [mul_sub, harg i, harg j]; ring
      rw [← mul_assoc, hc3 i j, harg_add, harg_sub,
        show -(-Complex.I * (ξ i.succ + ξ j.succ)) = Complex.I * (ξ i.succ + ξ j.succ) by ring,
        show -(-Complex.I * (ξ i.succ - ξ j.succ)) = Complex.I * (ξ i.succ - ξ j.succ) by ring]
    · ring

/-- Common two-sided slit-plane regularity domain in trigonometric coordinates for the inverse
comparison `\label{thm: BC2B}`. -/
def bc2bDomain (q r s lam : ℂ) (m : Fin d → ℂ) (γ : Fin (d + 1)) : Set (Fin (d + 1) → ℂ) :=
  bcTrigDomain d ∩
    {ξ | bc2bCoord q r s lam m γ ξ ∈ bnRatTargetDomain (bc2bK0 q r s) (bc2bK q r s m γ) γ}

/-- Membership characterization of `bc2bDomain`. -/
theorem bc2bDomain_def (q r s lam : ℂ) (m : Fin d → ℂ) (γ : Fin (d + 1)) (ξ : Fin (d + 1) → ℂ) :
    ξ ∈ bc2bDomain q r s lam m γ ↔
      ξ ∈ bcTrigDomain d ∧
        bc2bCoord q r s lam m γ ξ ∈ bnRatTargetDomain (bc2bK0 q r s) (bc2bK q r s m γ) γ := by rfl

/-- `bc2bDomain q r s lam m γ` is open in `Fin (d + 1) → ℂ`. -/
theorem isOpen_bc2bDomain (q r s lam : ℂ) (m : Fin d → ℂ) (γ : Fin (d + 1)) :
    IsOpen (bc2bDomain q r s lam m γ) := by
  have hcont : Continuous (bc2bCoord q r s lam m γ) := continuous_pi fun α ↦ by
    by_cases hα : α = γ
    · subst hα; simp only [bc2bCoord_gamma]; exact continuous_const.mul (continuous_apply 0)
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hα
      simp only [bc2bCoord_succAbove]; exact continuous_const.mul (continuous_apply i.succ)
  exact (isOpen_bcTrigDomain d).inter
    ((isOpen_bnRatTargetDomain (bc2bK0 q r s) (bc2bK q r s m γ) γ).preimage hcont)

/-- `bcTrigWitness d` lies in `bc2bDomain q r s lam m γ` whenever $q \neq 0$, $q \neq 2s$,
and $r + 8s + 2q(M - 2) \neq 0$. -/
theorem bcTrigWitness_mem_bc2bDomain {q r s lam : ℂ} {m : Fin d → ℂ} (hq : q ≠ 0)
    (hqs : q - 2 * s ≠ 0) (hD : r + 8 * s + 2 * q * (bcTrigParamSum m - 2) ≠ 0)
    (γ : Fin (d + 1)) :
    bcTrigWitness d ∈ bc2bDomain q r s lam m γ := by
  have hboth := bcTrigWitness_slit_both d
  have hK_eq := bc2b_paramSum_eq hq r s m γ
  have harg : ∀ i : Fin d,
      (bnRatParamSum (bc2bK0 q r s) (bc2bK q r s m γ) / bc2bK q r s m γ γ) *
        bc2bCoord q r s lam m γ (bcTrigWitness d) (γ.succAbove i) =
        -Complex.I * bcTrigWitness d i.succ := fun i ↦ by
    rw [hK_eq, bc2bK_gamma, bc2bCoord_succAbove,
      show 2 * q * (2 - bcTrigParamSum m) - r - 8 * s =
        -(r + 8 * s + 2 * q * (bcTrigParamSum m - 2)) by ring]
    have hD2 : r + s * 8 + q * 2 * (bcTrigParamSum m - 2) ≠ 0 := by convert hD using 1; ring
    field_simp [hq, hqs, hD, hD2]
  refine (bc2bDomain_def q r s lam m γ _).mpr ⟨bcTrigWitness_mem_bcTrigDomain d,
    (bnRatTargetDomain_def _ _ γ _).mpr ⟨?_, ?_⟩⟩
  · intro a ha; obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq ha
    rw [mul_assoc 2, mul_assoc 4, harg i,
      show 2 * (-Complex.I * bcTrigWitness d i.succ) =
        -(2 * Complex.I * bcTrigWitness d i.succ) by ring,
      show 4 * (-Complex.I * bcTrigWitness d i.succ) =
        -(4 * Complex.I * bcTrigWitness d i.succ) by ring]
    exact ⟨(hboth.1 i).1.2, (hboth.1 i).2.2⟩
  · intro a b hab ha hb
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq ha
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hb
    have hij : i < j := γ.succAbove_lt_succAbove_iff.mp hab
    rw [mul_assoc 2, mul_assoc 2, mul_add, mul_sub, harg i, harg j,
      show 2 * (-Complex.I * bcTrigWitness d i.succ + -Complex.I * bcTrigWitness d j.succ) =
        -(2 * Complex.I * (bcTrigWitness d i.succ + bcTrigWitness d j.succ)) by ring,
      show 2 * (-Complex.I * bcTrigWitness d i.succ - -Complex.I * bcTrigWitness d j.succ) =
        -(2 * Complex.I * (bcTrigWitness d i.succ - bcTrigWitness d j.succ)) by ring]
    exact ⟨(hboth.2 i j hij).1.2, (hboth.2 i j hij).2.2⟩

/-- `bc2bDomain q r s lam m γ` is nonempty whenever $q \neq 0$, $q \neq 2s$, and
$r + 8s + 2q(M - 2) \neq 0$. -/
theorem bc2bDomain_nonempty {q r s lam : ℂ} {m : Fin d → ℂ} (hq : q ≠ 0) (hqs : q - 2 * s ≠ 0)
    (hD : r + 8 * s + 2 * q * (bcTrigParamSum m - 2) ≠ 0) (γ : Fin (d + 1)) :
    (bc2bDomain q r s lam m γ).Nonempty :=
  ⟨bcTrigWitness d, bcTrigWitness_mem_bc2bDomain hq hqs hD γ⟩

/-- Inverse comparison theorem: on any open preconnected subset
$U \subseteq \mathrm{bc2bDomain}(q, r, s, \lambda, m, \gamma)$,
$\frac{\lambda}{R}\widehat{F}(\hat{x})$ and $\widetilde{F}(\xi)$ agree up to a complex quadratic
polynomial `quadPoly c0 c1 q2 ξ`. -/
theorem bcTrig_to_bnRat_eq_mod_quadPoly {q r s lam : ℂ} {m : Fin d → ℂ} (hq : q ≠ 0)
    (hqs : q - 2 * s ≠ 0) (hD : r + 8 * s + 2 * q * (bcTrigParamSum m - 2) ≠ 0)
    (hh : bcTrigH q r s m ≠ 0)
    (hlam_sq : lam ^ 2 = 2 * bcTrigH q r s m ^ 3 /
      (q * (r + 8 * s + 2 * q * (bcTrigParamSum m - 2))))
    (γ : Fin (d + 1)) {U : Set (Fin (d + 1) → ℂ)} (hU_open : IsOpen U)
    (hU_conn : IsPreconnected U) (hU_sub : U ⊆ bc2bDomain q r s lam m γ) :
    ∃ (c0 : ℂ) (c1 : Fin (d + 1) → ℂ) (q2 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ),
      ∀ ξ ∈ U,
        (lam / bc2bR q r s m) *
          bnRatLegendrePotential (bc2bK0 q r s) (bc2bK q r s m γ) γ
            (bc2bCoord q r s lam m γ ξ) =
          bcTrigPotential q r s lam m ξ + quadPoly c0 c1 q2 ξ := by
  have hlam : lam ≠ 0 := bc2b_lam_ne_zero hq hD hh hlam_sq
  have hkγ : bc2bK q r s m γ γ ≠ 0 := bc2bK_gamma_ne_zero hq hD γ
  have hK_eq := bc2b_paramSum_eq hq r s m γ
  have hK : bnRatParamSum (bc2bK0 q r s) (bc2bK q r s m γ) ≠ 0 := by
    rw [hK_eq]; exact div_ne_zero hqs hq
  have hKγ : bnRatParamSum (bc2bK0 q r s) (bc2bK q r s m γ) ≠ bc2bK q r s m γ γ := by
    rw [hK_eq, bc2bK_gamma]; intro heq
    have h0 : bcTrigH q r s m = 0 := by
      rw [bcTrigH_def]
      have h1 := congrArg (· * (2 * q)) heq
      have h2 : (q - 2 * s) / q * (2 * q) = 2 * (q - 2 * s) := by field_simp [hq]
      have h3 : (2 * q * (2 - bcTrigParamSum m) - r - 8 * s) / (2 * q) * (2 * q) =
          2 * q * (2 - bcTrigParamSum m) - r - 8 * s := by field_simp [hq]
      rw [h2, h3] at h1; linear_combination h1
    exact hh h0
  have hR : bc2bR q r s m ≠ 0 := bc2bR_ne_zero hq hqs hD
  have hσ := bc2b_sigma0_sq hq hqs hD hh hlam_sq γ
  obtain ⟨hq', hr', hs', hm', hlam'⟩ := b2bc_of_bc2b_params hq hqs hD hh γ (lam := lam)
  let e := bc2bLinearEquiv (γ := γ) hD hqs hh hlam
  let hHomeo := e.toContinuousLinearEquiv.toHomeomorph
  have hV_open : IsOpen (e '' U) := hHomeo.isOpenMap U hU_open
  have hV_conn : IsPreconnected (e '' U) :=
    hU_conn.image e hHomeo.continuous.continuousOn
  have hV_sub : e '' U ⊆ b2bcDomain (bc2bK0 q r s) (bc2bK q r s m γ) γ
      (lam * (q - 2 * s) / bcTrigH q r s m) := by
    rintro _ ⟨ξ, hξU, rfl⟩
    refine (b2bcDomain_def _ _ _ _ _).mpr ⟨(hU_sub hξU).2, ?_⟩
    simpa [e, b2bcCoord_bc2bCoord hq hqs hD hh hlam γ ξ] using (hU_sub hξU).1
  obtain ⟨c0, c1, q2, hquad⟩ := bnRat_to_bcTrig_eq_mod_quadPoly hkγ hK hKγ hR hσ
    hV_open hV_conn hV_sub
  let L : (Fin (d + 1) → ℂ) →ₗ[ℂ] (Fin (d + 1) → ℂ) := e.toLinearMap
  let w : ℂ := -(lam / bc2bR q r s m)
  refine ⟨w * c0, fun p ↦ w * ∑ i, c1 i * L (Pi.single p 1) i,
    Matrix.of fun p q' ↦ w * ∑ i, ∑ j, q2 i j * L (Pi.single p 1) i * L (Pi.single q' 1) j,
    fun ξ hξU ↦ ?_⟩
  have hq_pt := hquad (e ξ) ⟨ξ, hξU, rfl⟩
  simp only [e, bc2bLinearEquiv_apply, hq', hr', hs', hm', hlam',
    b2bcCoord_bc2bCoord hq hqs hD hh hlam γ ξ] at hq_pt
  have hpull : w * quadPoly c0 c1 q2 (bc2bCoord q r s lam m γ ξ) =
      quadPoly (w * c0) (fun p ↦ w * ∑ i, c1 i * L (Pi.single p 1) i)
        (Matrix.of fun p q' ↦ w * ∑ i, ∑ j, q2 i j * L (Pi.single p 1) i * L (Pi.single q' 1) j)
        ξ := by
    rw [show bc2bCoord q r s lam m γ ξ = L ξ from rfl, quadPoly_comp_linear, quadPoly_smul]
    simp only [Matrix.of_apply]
  have hscal := congrArg (w * ·) hq_pt
  have hlhs : w * ((bc2bR q r s m / lam) * bcTrigPotential q r s lam m ξ) =
      -bcTrigPotential q r s lam m ξ := by
    dsimp only [w]; field_simp [hR, hlam]
  rw [hlhs, mul_add, hpull] at hscal
  dsimp only [w] at hscal ⊢
  linear_combination hscal

end BC2BComparison

end Papers.arxiv_2407_20349
