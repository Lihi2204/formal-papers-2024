module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganbileg Bat-Ochir, Khongorzul Dorjgotov,
   Uuganbayar Zunderiya, "Solutions of time fractional anomalous diffusion equations with
   coefficients depending on both time and space variables", arXiv:2405.07285 (arXiv:2405.07285v1),
   https://arxiv.org/abs/2405.07285v1, DOI: https://doi.org/10.1007/s13540-026-00565-y. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07285.EulerCauchyODE
import PaperLib.Analysis.SpecialFunctions.FoxH.WrightOperators

/-!
# Generalized Wright Solutions of Fractional Euler–Cauchy Equations for `arXiv:2405.07285v1`

Formalizes Proposition 1 Part 2 ($\alpha > n$, generalized Wright function regime) of Bat-Ochir,
Dorjgotov, and Zunderiya (`arXiv:2405.07285v1`) under standard Lean axioms:

* $C^\infty$ regularity on $(0, \infty)$ for single modes `eulerCauchyWrightMode` and finite
  superpositions `eulerCauchyWrightSol`.
* Riemann–Liouville integrability and $C^\infty$ fractional-integral regularity for individual
  modes (`eulerCauchyWrightMode_riemannLiouvilleIntegrable`,
  `eulerCauchyWrightMode_contDiffOn_riemannLiouvilleIntegral`).
* Complex ODE solutions for individual modes ($1 \le k < 1 + \alpha$, including $n = 0$),
  superpositions over `Finset.Icc 1 ⌈α⌉₊` for arbitrary $\alpha > n$, and `eulerCauchyWrightSol`
  for non-integer $\alpha > n$.
* Real-valuedness and real ODE solutions under conjugate-permuted characteristic roots.

## Main declarations

* `Papers.arxiv_2405_07285.contDiffOn_eulerCauchyWrightMode`,
  `Papers.arxiv_2405_07285.contDiffOn_eulerCauchyWrightSol`
* `Papers.arxiv_2405_07285.eulerCauchyWrightMode_riemannLiouvilleIntegrable`,
  `Papers.arxiv_2405_07285.eulerCauchyWrightMode_contDiffOn_riemannLiouvilleIntegral`
* `Papers.arxiv_2405_07285.eulerCauchyWrightMode_solves_ode`,
  `Papers.arxiv_2405_07285.eulerCauchyWright_Icc_ceil_solves_ode`,
  `Papers.arxiv_2405_07285.eulerCauchyWrightSol_solves_ode`
* `Papers.arxiv_2405_07285.im_eulerCauchyWrightMode_eq_zero_of_conj_perm`,
  `Papers.arxiv_2405_07285.im_eulerCauchyWrightSol_eq_zero_of_conj_perm`,
  `Papers.arxiv_2405_07285.re_eulerCauchyWrightMode_solves_real_ode`,
  `Papers.arxiv_2405_07285.re_eulerCauchyWright_Icc_ceil_solves_real_ode`,
  `Papers.arxiv_2405_07285.re_eulerCauchyWrightSol_solves_real_ode`

## Source correspondence

* `main.tex` (`arXiv:2405.07285v1`):
  * `\label{thm1}`, `\label{uuu3}` (`main.tex:288-295, 344-382`): generalized Wright regime.
-/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff Real Topology

namespace Papers.arxiv_2405_07285

/-! ### Proposition 1 Part 2: Generalized Wright Solutions ($\alpha > n$) -/

section WrightRegime

private lemma eulerCauchyWright_ha (α : ℝ) (m n : ℕ) (s : Fin n → ℂ) (k : ℕ) :
    ∀ i : Fin ((n + m) + 1), 0 < (eulerCauchyWrightUpperPairs α m n s k i).2 := fun i ↦ by
  rw [eulerCauchyWrightUpperPairs_apply]
  exact one_pos

private lemma eulerCauchyWright_hb {α : ℝ} {n : ℕ} (hα : (n : ℝ) < α) (m k : ℕ) :
    ∀ j : Fin 1, 0 < (![(((1 + α - (k : ℝ) : ℝ) : ℂ), α + (m : ℝ))] j).2 := by
  intro j; fin_cases j
  have hα_pos : 0 < α := lt_of_le_of_lt (Nat.cast_nonneg n) hα
  change 0 < α + (m : ℝ)
  positivity

private lemma eulerCauchyWright_index {α : ℝ} {n : ℕ} (hα : (n : ℝ) < α) (m : ℕ)
    (s : Fin n → ℂ) (k : ℕ) :
    -1 < Complex.foxWrightIndex (eulerCauchyWrightUpperPairs α m n s k)
        ![(((1 + α - (k : ℝ) : ℝ) : ℂ), α + (m : ℝ))] := by
  rw [Complex.foxWrightIndex_def]
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, eulerCauchyWrightUpperPairs_apply,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add,
    Nat.cast_one]
  linarith

private lemma eulerCauchyWrightMode_eq_cpow_mul {α : ℝ} {m n : ℕ} (a_top : ℝ) (s : Fin n → ℂ)
    (k : ℕ) {t : ℝ} (ht : 0 < t) :
    eulerCauchyWrightMode α m n a_top s k t =
      (t : ℂ) ^ ((α - (k : ℝ) : ℝ) : ℂ) *
        Complex.foxWright (eulerCauchyWrightUpperPairs α m n s k)
          ![(((1 + α - (k : ℝ) : ℝ) : ℂ), α + (m : ℝ))]
          (((a_top * (α + (m : ℝ)) ^ (m + n) : ℝ) : ℂ) *
            ((t ^ (α + (m : ℝ)) : ℝ) : ℂ)) := by
  rw [eulerCauchyWrightMode_def, Complex.ofReal_cpow ht.le, Complex.ofReal_mul]

/-- Smoothness ($C^\infty$) of `eulerCauchyWrightMode α m n a_top s k` on $(0, \infty)$ for all
$n, m, k \in \mathbb{N}$, $a_{\mathrm{top}} \in \mathbb{R}$, $s : \mathrm{Fin}\,n \to \mathbb{C}$,
and $\alpha > n$. -/
theorem contDiffOn_eulerCauchyWrightMode {α : ℝ} {m n : ℕ} (hα : (n : ℝ) < α)
    (a_top : ℝ) (s : Fin n → ℂ) (k : ℕ) :
    ContDiffOn ℝ ∞ (eulerCauchyWrightMode α m n a_top s k) (Set.Ioi 0) := by
  have hcd := Complex.contDiffOn_cpow_mul_foxWright
    (eulerCauchyWrightUpperPairs α m n s k)
    ![(((1 + α - (k : ℝ) : ℝ) : ℂ), α + (m : ℝ))]
    (eulerCauchyWright_ha α m n s k) (eulerCauchyWright_hb hα m k)
    (eulerCauchyWright_index hα m s k)
    ((α - (k : ℝ) : ℝ) : ℂ) ((a_top * (α + (m : ℝ)) ^ (m + n) : ℝ) : ℂ) (α + (m : ℝ))
  exact hcd.congr fun t ht ↦ eulerCauchyWrightMode_eq_cpow_mul a_top s k ht

/-- Smoothness ($C^\infty$) of `eulerCauchyWrightSol α m n a_top s c` on $(0, \infty)$ for all
$\alpha > n$. -/
theorem contDiffOn_eulerCauchyWrightSol {α : ℝ} {m n : ℕ} (hα : (n : ℝ) < α)
    (a_top : ℝ) (s : Fin n → ℂ) (c : ℕ → ℂ) :
    ContDiffOn ℝ ∞ (eulerCauchyWrightSol α m n a_top s c) (Set.Ioi 0) := by
  have hsum : ContDiffOn ℝ ∞
      (fun z ↦ ∑ k ∈ Finset.Icc 1 (⌊α⌋₊ + 1), c k * eulerCauchyWrightMode α m n a_top s k z)
      (Set.Ioi 0) :=
    ContDiffOn.sum fun k _ ↦
      (contDiffOn_const (c := c k)).mul (contDiffOn_eulerCauchyWrightMode hα a_top s k)
  exact hsum.congr fun z _ ↦ eulerCauchyWrightSol_def α m n a_top s c z

private def shiftLastToZero (N : ℕ) : Equiv.Perm (Fin (N + 1)) where
  toFun := Fin.cases (Fin.last N) Fin.castSucc
  invFun := Fin.lastCases 0 Fin.succ
  left_inv x := by
    refine Fin.cases ?_ ?_ x
    · simp
    · intro i; simp
  right_inv x := by
    refine Fin.lastCases ?_ ?_ x
    · simp
    · intro i; simp

private lemma shiftLastToZero_zero (N : ℕ) : shiftLastToZero N 0 = Fin.last N := by
  simp [shiftLastToZero]

private lemma shiftLastToZero_succ (N : ℕ) (i : Fin N) :
    shiftLastToZero N i.succ = i.castSucc := by
  simp [shiftLastToZero]

private lemma eulerCauchyWrightMode_eq_rpow_smul_foxWright
    (α : ℝ) (m n : ℕ) (a_top : ℝ) (s : Fin n → ℂ) (k : ℕ) :
    eulerCauchyWrightMode α m n a_top s k =
      fun t : ℝ ↦ (t ^ (1 + α - (k : ℝ) - 1)) •
        Complex.foxWright (eulerCauchyWrightUpperPairs α m n s k)
          ![(((1 + α - (k : ℝ) : ℝ) : ℂ), α + (m : ℝ))]
          (((a_top * (α + (m : ℝ)) ^ (m + n) : ℝ) : ℂ) * ((t ^ (α + (m : ℝ)) : ℝ) : ℂ)) := by
  ext t
  rw [eulerCauchyWrightMode_def, Complex.real_smul,
    show (1 + α - (k : ℝ) - 1 : ℝ) = α - (k : ℝ) by ring, ← Complex.ofReal_mul]

private lemma eulerCauchyWrightMode_eq_rpow_smul_foxWright_perm
    (α : ℝ) (m n : ℕ) (a_top : ℝ) (s : Fin n → ℂ) (k : ℕ) :
    eulerCauchyWrightMode α m n a_top s k =
      fun t : ℝ ↦ (t ^ (1 + α - (k : ℝ) - 1)) •
        Complex.foxWright (eulerCauchyWrightUpperPairs α m n s k ∘ shiftLastToZero (n + m))
          ![(((1 + α - (k : ℝ) : ℝ) : ℂ), α + (m : ℝ))]
          (((a_top * (α + (m : ℝ)) ^ (m + n) : ℝ) : ℂ) * ((t ^ (α + (m : ℝ)) : ℝ) : ℂ)) := by
  rw [eulerCauchyWrightMode_eq_rpow_smul_foxWright]
  ext t
  rw [Complex.foxWright_comp_equiv_left]

private lemma eulerCauchyWrightUpperPairs_perm_zero (α : ℝ) (m n : ℕ) (s : Fin n → ℂ) (k : ℕ) :
    (eulerCauchyWrightUpperPairs α m n s k ∘ shiftLastToZero (n + m)) 0 = (1, 1) := by
  simp only [Function.comp_apply, shiftLastToZero_zero, eulerCauchyWrightUpperPairs_apply,
    eulerCauchyWrightUpperA_def, Fin.snoc_last]

private lemma eulerCauchyWright_perm_index {α : ℝ} {n : ℕ} (hα : (n : ℝ) < α) (m : ℕ)
    (s : Fin n → ℂ) (k : ℕ) :
    -1 < Complex.foxWrightIndex
        (eulerCauchyWrightUpperPairs α m n s k ∘ shiftLastToZero (n + m))
        ![(((1 + α - (k : ℝ) : ℝ) : ℂ), α + (m : ℝ))] := by
  let B₀ : Fin 1 → ℂ × ℝ := ![(((1 + α - (k : ℝ) : ℝ) : ℂ), α + (m : ℝ))]
  change -1 < Complex.foxWrightIndex
    (eulerCauchyWrightUpperPairs α m n s k ∘ shiftLastToZero (n + m)) (B₀ ∘ Equiv.refl (Fin 1))
  rw [Complex.foxWrightIndex_comp_equiv (shiftLastToZero (n + m)) (Equiv.refl (Fin 1))]
  exact eulerCauchyWright_index hα m s k

private lemma realEulerLinearChain_foxWright_step {α : ℝ} {m n : ℕ} (hα : (n : ℝ) < α)
    (a_top : ℝ) (s : Fin n → ℂ) (k : ℕ)
    (hs_pole : ∀ (i : Fin n) (r : ℕ),
      (((α - (k : ℝ) : ℝ) : ℂ) - s i) / ((α + (m : ℝ) : ℝ) : ℂ) + (r : ℂ) ≠ 0)
    (l : ℕ) (hl : l ≤ n) {w : ℝ} (hw : 0 < w) :
    let c_w : ℂ := ((a_top * (α + (m : ℝ)) ^ (m + n) : ℝ) : ℂ)
    let B : Fin 1 → ℂ × ℝ := ![(((1 + α - (k : ℝ) : ℝ) : ℂ), α + (m : ℝ))]
    let A₀ := eulerCauchyWrightUpperPairs α m n s k
    let W : (Fin ((n + m) + 1) → ℂ × ℝ) → ℝ → ℂ := fun A t ↦
      (t : ℂ) ^ ((α - (k : ℝ) : ℝ) : ℂ) *
        Complex.foxWright A B (c_w * ((t ^ (α + (m : ℝ)) : ℝ) : ℂ))
    Complex.realEulerLinearChain l (fun i : Fin l ↦ s ⟨i.1, lt_of_lt_of_le i.2 hl⟩)
        (eulerCauchyWrightMode α m n a_top s k) w =
      ((α + (m : ℝ) : ℝ) : ℂ) ^ l *
        W (fun i : Fin ((n + m) + 1) ↦
          if i.1 < l then ((A₀ i).1 + 1, 1) else A₀ i) w := by
  intro c_w B A₀ W
  have hα_pos : 0 < α := lt_of_le_of_lt (Nat.cast_nonneg n) hα
  have hαm : 0 < α + (m : ℝ) := by positivity
  have hB : ∀ j : Fin 1, 0 < (B j).2 := eulerCauchyWright_hb hα m k
  have hweq : EqOn (eulerCauchyWrightMode α m n a_top s k) (W A₀) (Set.Ioi 0) :=
    fun t ht ↦ eulerCauchyWrightMode_eq_cpow_mul a_top s k ht
  rw [realEulerLinearChain_congr_Ioi l _ hweq hw]
  induction l generalizing w with
  | zero =>
    simp [Complex.realEulerLinearChain_zero]
  | succ l ih =>
    have hl_le : l ≤ n := Nat.le_of_succ_le hl
    let A_l : Fin ((n + m) + 1) → ℂ × ℝ := fun i ↦
      if i.1 < l then ((A₀ i).1 + 1, 1) else A₀ i
    have hinit : Fin.init (fun i : Fin (l + 1) ↦ s ⟨i.1, lt_of_lt_of_le i.2 hl⟩) =
        fun i : Fin l ↦ s ⟨i.1, lt_of_lt_of_le i.2 hl_le⟩ := by
      ext i; rfl
    have hlast : (⟨(Fin.last l).1, lt_of_lt_of_le (Fin.last l).isLt hl⟩ : Fin n) =
        ⟨l, hl⟩ := by
      ext; simp
    have hev : Complex.realEulerLinearChain l
        (Fin.init (fun i : Fin (l + 1) ↦ s ⟨i.1, lt_of_lt_of_le i.2 hl⟩)) (W A₀) =ᶠ[𝓝 w]
        fun u ↦ ((α + (m : ℝ) : ℝ) : ℂ) ^ l * W A_l u := by
      filter_upwards [Ioi_mem_nhds hw] with u hu
      rw [hinit]
      exact ih hl_le (mem_Ioi.mp hu)
    rw [Complex.realEulerLinearChain_succ, Complex.realEulerDeriv_apply, hev.deriv_eq,
      hinit, ih hl_le hw, deriv_const_mul_field', hlast]
    let idx : Fin ((n + m) + 1) := Fin.castSucc (Fin.castAdd m ⟨l, hl⟩)
    have hA_l_snd : ∀ i, (A_l i).2 = 1 := fun i ↦ by
      dsimp [A_l, A₀]
      split_ifs <;> simp [eulerCauchyWrightUpperPairs_apply]
    have ha_l : ∀ i, 0 < (A_l i).2 := fun i ↦ by rw [hA_l_snd i]; exact one_pos
    have hΔ_l : -1 < Complex.foxWrightIndex A_l B := by
      have hidx_eq : Complex.foxWrightIndex A_l B = Complex.foxWrightIndex A₀ B := by
        simp [Complex.foxWrightIndex_def, hA_l_snd, A₀]
      rw [hidx_eq]
      exact eulerCauchyWright_index hα m s k
    have hA_idx : A_l idx =
        ((((α - (k : ℝ) : ℝ) : ℂ) - s ⟨l, hl⟩) / ((α + (m : ℝ) : ℝ) : ℂ), 1) := by
      have hnl : ¬ idx.1 < l := by dsimp [idx]; omega
      dsimp only [A_l, A₀]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnl, eulerCauchyWrightUpperPairs_apply,
        eulerCauchyWrightUpperA_def, Fin.snoc_castSucc, Fin.append_left]
    have hshift := Complex.eulerShift_cpow_mul_foxWright A_l B ha_l hB hΔ_l idx
      (α + (m : ℝ)) (-s ⟨l, hl⟩) c_w one_ne_zero
      (fun r ↦ by
        rw [hA_idx]
        simpa only [Complex.ofReal_one, one_mul] using hs_pole ⟨l, hl⟩ r)
      hw
    have hexp_eq : (A_l idx).1 * ((α + (m : ℝ) : ℝ) : ℂ) / ((A_l idx).2 : ℂ) -
          1 * (-s ⟨l, hl⟩) = ((α - (k : ℝ) : ℝ) : ℂ) := by
      rw [hA_idx]
      have hαm_ne : ((α + (m : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hαm.ne'
      dsimp only
      rw [Complex.ofReal_one, div_one, one_mul, div_mul_cancel₀ _ hαm_ne]
      ring
    have hpref_eq : ((α + (m : ℝ) : ℝ) : ℂ) / (((A_l idx).2 : ℂ) * 1) =
        ((α + (m : ℝ) : ℝ) : ℂ) := by
      rw [hA_idx]; simp
    have hupd_eq : Function.update A_l idx ((A_l idx).1 + 1, (A_l idx).2) =
        fun i : Fin ((n + m) + 1) ↦ if i.1 < l + 1 then ((A₀ i).1 + 1, 1) else A₀ i := by
      ext i
      · by_cases hieq : i = idx
        · subst hieq
          have hi1 : idx.1 < l + 1 := by dsimp [idx]; omega
          have hi0 : ¬ idx.1 < l := by dsimp [idx]; omega
          simp [A_l, hi1, hi0]
        · have hi_ne : i.1 ≠ l := fun h ↦ hieq (Fin.ext h)
          have hiff : i.1 < l + 1 ↔ i.1 < l := by omega
          simp [A_l, hieq, hiff]
      · by_cases hieq : i = idx
        · subst hieq
          have hi1 : idx.1 < l + 1 := by dsimp [idx]; omega
          simp [hi1, hA_l_snd idx]
        · have hi_ne : i.1 ≠ l := fun h ↦ hieq (Fin.ext h)
          have hiff : i.1 < l + 1 ↔ i.1 < l := by omega
          simp [A_l, hieq, hiff, hA_l_snd i]
    rw [hexp_eq, hpref_eq, hupd_eq] at hshift
    dsimp only at hshift ⊢
    rw [one_div_one, one_mul] at hshift
    have hcalc : (w : ℂ) * (((α + (m : ℝ) : ℝ) : ℂ) ^ l * deriv (W A_l) w) -
          s ⟨l, hl⟩ * (((α + (m : ℝ) : ℝ) : ℂ) ^ l * W A_l w) =
        ((α + (m : ℝ) : ℝ) : ℂ) ^ l *
          ((w : ℂ) * deriv (W A_l) w + (-s ⟨l, hl⟩) * W A_l w) := by ring
    rw [hcalc]
    have hstep_w : (w : ℂ) * deriv (W A_l) w + (-s ⟨l, hl⟩) * W A_l w =
        ((α + (m : ℝ) : ℝ) : ℂ) *
          W (fun i : Fin ((n + m) + 1) ↦ if i.1 < l + 1 then ((A₀ i).1 + 1, 1) else A₀ i) w := by
      dsimp only [W]
      rw [← mul_assoc ((α + (m : ℝ) : ℝ) : ℂ) ((w : ℂ) ^ _) _]
      exact hshift
    rw [hstep_w]
    change ((α + (m : ℝ) : ℝ) : ℂ) ^ l * (((α + (m : ℝ) : ℝ) : ℂ) * W _ w) =
      ((α + (m : ℝ) : ℝ) : ℂ) ^ (l + 1) * W _ w
    rw [pow_succ']
    ring

/-- Single-mode generalized Wright solution of the fractional Euler–Cauchy equation on
$(0, \infty)$ for any $n, m \in \mathbb{N}$ (including $n = 0$), $a_{\mathrm{top}} \in \mathbb{R}$,
$\alpha > n$, and $1 \le k < 1 + \alpha$ avoiding upper Gamma poles. -/
theorem eulerCauchyWrightMode_solves_ode {n m : ℕ} {α : ℝ} (hα : (n : ℝ) < α)
    (a : Fin (n + 1) → ℝ) (a_top : ℝ) (s : Fin n → ℂ)
    (hfact : (Polynomial.eulerCauchyCharPoly n a).map Complex.ofRealHom =
      Polynomial.C (a_top : ℂ) * ∏ i : Fin n, (Polynomial.X - Polynomial.C (s i)))
    {k : ℕ} (hk_ge : 1 ≤ k) (hk_lt : (k : ℝ) < 1 + α)
    (hs_pole : ∀ (i : Fin n) (r : ℕ),
      (((α - (k : ℝ) : ℝ) : ℂ) - s i) / ((α + (m : ℝ) : ℝ) : ℂ) + (r : ℂ) ≠ 0)
    {z : ℝ} (hz : 0 < z) :
    MeasureTheory.riemannLiouvilleDerivOrder (⌊α⌋₊ + 1) α 0
        (eulerCauchyWrightMode α m n a_top s k) z =
      ((z ^ m : ℝ) : ℂ) * eulerCauchyOp n a (eulerCauchyWrightMode α m n a_top s k) z := by
  have hα_pos : 0 < α := lt_of_le_of_lt (Nat.cast_nonneg n) hα
  have hαm : 0 < α + (m : ℝ) := by positivity
  let c_w : ℂ := ((a_top * (α + (m : ℝ)) ^ (m + n) : ℝ) : ℂ)
  let B₀ : Fin 1 → ℂ × ℝ := ![(((1 + α - (k : ℝ) : ℝ) : ℂ), α + (m : ℝ))]
  let A₀ := eulerCauchyWrightUpperPairs α m n s k
  let A_rhs : Fin ((n + m) + 1) → ℂ × ℝ := fun i ↦
    if i.1 < n then ((A₀ i).1 + 1, 1) else A₀ i
  have hcd : ContDiffOn ℝ n (eulerCauchyWrightMode α m n a_top s k) (Set.Ioi 0) :=
    (contDiffOn_eulerCauchyWrightMode hα a_top s k).of_le (by norm_cast; exact le_top)
  have hrhs_chain := realEulerLinearChain_foxWright_step hα a_top s k hs_pole n le_rfl hz
  have hrhs : ((z ^ m : ℝ) : ℂ) * eulerCauchyOp n a (eulerCauchyWrightMode α m n a_top s k) z =
      (a_top : ℂ) * (((α + (m : ℝ) : ℝ) : ℂ) ^ n) * ((z ^ (α + (m : ℝ) - (k : ℝ)) : ℝ) : ℂ) *
        Complex.foxWright (A_rhs ∘ shiftLastToZero (n + m)) B₀
          (c_w * ((z ^ (α + (m : ℝ)) : ℝ) : ℂ)) := by
    rw [eulerCauchyOp_eq_realEulerLinearChain a a_top s hfact hcd hz, hrhs_chain]
    dsimp only [A_rhs, A₀, B₀, c_w]
    rw [Complex.foxWright_comp_equiv_left (shiftLastToZero (n + m))]
    have hz_exp : z ^ (m : ℝ) * z ^ (α - (k : ℝ)) = z ^ (α + (m : ℝ) - (k : ℝ)) := by
      rw [← Real.rpow_add hz]
      congr 1; ring
    have hz_mul : ((z ^ m : ℝ) : ℂ) * ((z ^ (α - (k : ℝ)) : ℝ) : ℂ) =
        ((z ^ (α + (m : ℝ) - (k : ℝ)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.rpow_natCast z m, hz_exp]
    rw [← Complex.ofReal_cpow hz.le, ← Complex.ofReal_mul]
    set F := Complex.foxWright
      (fun i ↦ if i.1 < n then ((eulerCauchyWrightUpperPairs α m n s k i).1 + 1, 1)
        else eulerCauchyWrightUpperPairs α m n s k i)
      ![(((1 + α - (k : ℝ) : ℝ) : ℂ), α + (m : ℝ))]
      (((a_top * (α + (m : ℝ)) ^ (m + n) * z ^ (α + (m : ℝ)) : ℝ) : ℂ))
    calc ((z ^ m : ℝ) : ℂ) * ((a_top : ℂ) * (((α + (m : ℝ) : ℝ) : ℂ) ^ n *
            (((z ^ (α - (k : ℝ)) : ℝ) : ℂ) * F)))
        = (a_top : ℂ) * (((α + (m : ℝ) : ℝ) : ℂ) ^ n) *
            (((z ^ m : ℝ) : ℂ) * ((z ^ (α - (k : ℝ)) : ℝ) : ℂ)) * F := by ring
      _ = (a_top : ℂ) * (((α + (m : ℝ) : ℝ) : ℂ) ^ n) *
            ((z ^ (α + (m : ℝ) - (k : ℝ)) : ℝ) : ℂ) * F := by rw [hz_mul]
  let b₀ : ℝ := 1 + α - (k : ℝ)
  have hb₀ : 0 < b₀ := by dsimp only [b₀]; linarith
  let A_perm := A₀ ∘ shiftLastToZero (n + m)
  have ha0 : A_perm 0 = (1, 1) := eulerCauchyWrightUpperPairs_perm_zero α m n s k
  have ha_perm : ∀ i, 0 < (A_perm i).2 := fun i ↦ eulerCauchyWright_ha α m n s k _
  have hB : ∀ j : Fin 1, 0 < (B₀ j).2 := eulerCauchyWright_hb hα m k
  have hΔ_perm : -1 < Complex.foxWrightIndex A_perm B₀ := eulerCauchyWright_perm_index hα m s k
  have hlhs_fun : eulerCauchyWrightMode α m n a_top s k =
      fun t : ℝ ↦ (t ^ (b₀ - 1)) • Complex.foxWright A_perm B₀
        (c_w * ((t ^ (B₀ 0).2 : ℝ) : ℂ)) :=
    eulerCauchyWrightMode_eq_rpow_smul_foxWright_perm α m n a_top s k
  have hm_vanish : ∀ r : ℕ, r < 1 → ∃ q : ℕ, b₀ + (r : ℝ) * (B₀ 0).2 - α = -(q : ℝ) := by
    intro r hr
    have hr0 : r = 0 := by omega
    subst hr0
    refine ⟨k - 1, ?_⟩
    dsimp only [b₀]
    rw [Nat.cast_sub hk_ge, Nat.cast_one]
    ring
  have hlhs := Complex.riemannLiouvilleDerivOrder_floor_rpow_mul_foxWright
    A_perm B₀ ha_perm hB ha0 (b₀ := b₀) rfl hb₀ hΔ_perm α c_w hm_vanish hz
  let A_lhs : Fin ((n + m) + 1) → ℂ × ℝ := Fin.cons (1, 1)
    (fun i : Fin (n + m) ↦
      ((A_perm i.succ).1 + (1 : ℂ) * ((A_perm i.succ).2 : ℂ), (A_perm i.succ).2))
  let B_lhs : Fin 1 → ℂ × ℝ :=
    Fin.cons (((b₀ + (1 : ℕ) * (B₀ 0).2 - α : ℝ) : ℂ), (B₀ 0).2)
      (fun j : Fin 0 ↦ ((B₀ j.succ).1 + (1 : ℂ) * ((B₀ j.succ).2 : ℂ), (B₀ j.succ).2))
  have hB_lhs : B_lhs = ![(((1 + α - (k : ℝ) + (m : ℝ) : ℝ) : ℂ), α + (m : ℝ))] := by
    ext j <;> fin_cases j <;> simp [B_lhs, B₀, b₀]; ring
  have hterm_eq : ∀ j : ℕ,
      (((α + (m : ℝ) : ℝ) : ℂ) ^ m) * Complex.foxWrightCoeff A_lhs B_lhs j =
        Complex.foxWrightCoeff (A_rhs ∘ shiftLastToZero (n + m)) B₀ j := fun j ↦ by
    have hAr0 : (A_rhs ∘ shiftLastToZero (n + m)) 0 = (1, 1) := by
      simp only [Function.comp_apply, shiftLastToZero_zero, A_rhs, A₀]
      have hnl : ¬ (Fin.last (n + m)).1 < n := by simp
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnl, eulerCauchyWrightUpperPairs_apply,
        eulerCauchyWrightUpperA_def, Fin.snoc_last]
    have hAl0 : A_lhs 0 = (1, 1) := rfl
    have hfac : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have hcoeff_L : Complex.foxWrightCoeff A_lhs B_lhs j =
        (∏ i : Fin (n + m), Complex.Gamma ((A_lhs i.succ).1 + ((A_lhs i.succ).2 : ℂ) * (j : ℂ))) /
          Complex.Gamma ((B_lhs 0).1 + ((B_lhs 0).2 : ℂ) * (j : ℂ)) := by
      rw [Complex.foxWrightCoeff_def, Fin.prod_univ_succ, hAl0, Fin.prod_univ_one]
      simp only [Complex.ofReal_one, one_mul]
      rw [add_comm (1 : ℂ), Complex.Gamma_nat_eq_factorial,
        mul_comm (j.factorial : ℂ) _, mul_div_mul_right _ _ hfac]
    have hcoeff_R : Complex.foxWrightCoeff (A_rhs ∘ shiftLastToZero (n + m)) B₀ j =
        (∏ i : Fin (n + m), Complex.Gamma
          (((A_rhs (shiftLastToZero (n + m) i.succ)).1) +
            ((A_rhs (shiftLastToZero (n + m) i.succ)).2 : ℂ) * (j : ℂ))) /
          Complex.Gamma ((B₀ 0).1 + ((B₀ 0).2 : ℂ) * (j : ℂ)) := by
      rw [Complex.foxWrightCoeff_def, Fin.prod_univ_succ]
      change (Complex.Gamma (((A_rhs ∘ shiftLastToZero (n + m)) 0).1 +
          (((A_rhs ∘ shiftLastToZero (n + m)) 0).2 : ℂ) * (j : ℂ)) * _) / _ = _
      rw [hAr0, Fin.prod_univ_one]
      simp only [Complex.ofReal_one, one_mul]
      rw [add_comm (1 : ℂ), Complex.Gamma_nat_eq_factorial,
        mul_comm (j.factorial : ℂ) _, mul_div_mul_right _ _ hfac]
      rfl
    rw [hcoeff_L, hcoeff_R, hB_lhs]
    have hprod_L : (∏ i : Fin (n + m),
          Complex.Gamma ((A_lhs i.succ).1 + ((A_lhs i.succ).2 : ℂ) * (j : ℂ))) =
        (∏ i : Fin n, Complex.Gamma
          ((((α - (k : ℝ) : ℝ) : ℂ) - s i) / ((α + (m : ℝ) : ℝ) : ℂ) + 1 + (j : ℂ))) *
        (∏ i : Fin m, Complex.Gamma
          (((i.1 + 1 : ℕ) : ℂ) / ((α + (m : ℝ) : ℝ) : ℂ) +
            ((((α - (k : ℝ) : ℝ) : ℂ) / ((α + (m : ℝ) : ℝ) : ℂ)) + (j : ℂ)) + 1)) := by
      rw [Fin.prod_univ_add]
      congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        dsimp [A_lhs, A_perm, A₀]
        rw [Fin.cons_succ, shiftLastToZero_succ, eulerCauchyWrightUpperPairs_apply,
          eulerCauchyWrightUpperA_def, Fin.snoc_castSucc, Fin.append_left]
        simp [add_assoc]
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        dsimp [A_lhs, A_perm, A₀]
        rw [Fin.cons_succ, shiftLastToZero_succ, eulerCauchyWrightUpperPairs_apply,
          eulerCauchyWrightUpperA_def, Fin.snoc_castSucc, Fin.append_right]
        simp only [Complex.ofReal_one, one_mul]
        congr 1
        push_cast
        have hαm_ne : ((α + (m : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hαm.ne'
        field_simp [hαm_ne]
        ring
    have hprod_R : (∏ i : Fin (n + m), Complex.Gamma
          (((A_rhs (shiftLastToZero (n + m) i.succ)).1) +
            ((A_rhs (shiftLastToZero (n + m) i.succ)).2 : ℂ) * (j : ℂ))) =
        (∏ i : Fin n, Complex.Gamma
          ((((α - (k : ℝ) : ℝ) : ℂ) - s i) / ((α + (m : ℝ) : ℝ) : ℂ) + 1 + (j : ℂ))) *
        (∏ i : Fin m, Complex.Gamma
          (((i.1 + 1 : ℕ) : ℂ) / ((α + (m : ℝ) : ℝ) : ℂ) +
            ((((α - (k : ℝ) : ℝ) : ℂ) / ((α + (m : ℝ) : ℝ) : ℂ)) + (j : ℂ)))) := by
      rw [Fin.prod_univ_add]
      congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [shiftLastToZero_succ]
        have hlt : (Fin.castSucc (Fin.castAdd m i)).1 < n := i.isLt
        simp only [A_rhs, hlt, ↓reduceIte, Complex.ofReal_one, one_mul, A₀,
          eulerCauchyWrightUpperPairs_apply, eulerCauchyWrightUpperA_def, Fin.snoc_castSucc,
          Fin.append_left]
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [shiftLastToZero_succ]
        have hnl : ¬ (Fin.castSucc (Fin.natAdd n i)).1 < n := by simp
        simp only [A_rhs, hnl, ↓reduceIte, A₀, eulerCauchyWrightUpperPairs_apply,
          eulerCauchyWrightUpperA_def, Fin.snoc_castSucc, Fin.append_right, Complex.ofReal_one,
          one_mul]
        congr 1
        push_cast
        have hαm_ne : ((α + (m : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hαm.ne'
        field_simp [hαm_ne]
        ring
    have ha_ne : ((α + (m : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hαm.ne'
    let b_step : ℂ := ((α - (k : ℝ) : ℝ) : ℂ) / ((α + (m : ℝ) : ℝ) : ℂ) + (j : ℂ)
    have hno_pole : ∀ r : ℕ, 1 + ((α + (m : ℝ) : ℝ) : ℂ) * b_step ≠ -(r : ℂ) := fun r hr ↦ by
      have hmul_b : ((α + (m : ℝ) : ℝ) : ℂ) * b_step =
          ((α - (k : ℝ) : ℝ) : ℂ) + ((α + (m : ℝ) : ℝ) : ℂ) * (j : ℂ) := by
        dsimp only [b_step]; field_simp [ha_ne]
      have hre : (1 + ((α + (m : ℝ) : ℝ) : ℂ) * b_step).re =
          1 + α - (k : ℝ) + (α + (m : ℝ)) * (j : ℝ) := by
        rw [hmul_b]; simp; ring
      have hr_re : (-(r : ℂ)).re = -(r : ℝ) := by simp
      have hj_nn : 0 ≤ (α + (m : ℝ)) * (j : ℝ) := mul_nonneg hαm.le j.cast_nonneg
      linarith [congrArg Complex.re hr, Nat.cast_nonneg (α := ℝ) r]
    have hstep := Complex.inv_Gamma_add_nat_mul_prod_fin_Gamma_add_one ha_ne m hno_pole
    have hG_L :
        (((![(((1 + α - (k : ℝ) + (m : ℝ) : ℝ) : ℂ), α + (m : ℝ))] : Fin 1 → ℂ × ℝ) 0).1 +
          ((![(((1 + α - (k : ℝ) + (m : ℝ) : ℝ) : ℂ), α + (m : ℝ))] : Fin 1 → ℂ × ℝ) 0).2 *
            (j : ℂ)) =
        1 + ((α + (m : ℝ) : ℝ) : ℂ) * b_step + (m : ℂ) := by
      simp only [Matrix.cons_val_zero]
      dsimp only [b_step]
      field_simp [ha_ne]
      push_cast; ring
    have hG_R : ((B₀ 0).1 + ((B₀ 0).2 : ℂ) * (j : ℂ)) =
        1 + ((α + (m : ℝ) : ℝ) : ℂ) * b_step := by
      dsimp only [B₀, b_step]
      field_simp [ha_ne]
      push_cast; ring
    rw [hprod_L, hprod_R, hG_L, hG_R]
    set P := ∏ i : Fin n, Complex.Gamma
      ((((α - (k : ℝ) : ℝ) : ℂ) - s i) / ((α + (m : ℝ) : ℝ) : ℂ) + 1 + (j : ℂ))
    set Q1 := ∏ i : Fin m, Complex.Gamma
      (((i.1 + 1 : ℕ) : ℂ) / ((α + (m : ℝ) : ℝ) : ℂ) + b_step + 1)
    set Q0 := ∏ i : Fin m, Complex.Gamma
      (((i.1 + 1 : ℕ) : ℂ) / ((α + (m : ℝ) : ℝ) : ℂ) + b_step)
    set G1 := Complex.Gamma (1 + ((α + (m : ℝ) : ℝ) : ℂ) * b_step + (m : ℂ))
    set G0 := Complex.Gamma (1 + ((α + (m : ℝ) : ℝ) : ℂ) * b_step)
    have hstep' : G1⁻¹ * Q1 = (((α + (m : ℝ) : ℝ) : ℂ) ^ m)⁻¹ * (G0⁻¹ * Q0) := by
      rw [mul_inv, mul_assoc] at hstep
      exact hstep
    have hpow_ne : (((α + (m : ℝ) : ℝ) : ℂ) ^ m) ≠ 0 := pow_ne_zero m ha_ne
    calc (((α + (m : ℝ) : ℝ) : ℂ) ^ m) * (P * Q1 / G1)
        = P * ((((α + (m : ℝ) : ℝ) : ℂ) ^ m) * (G1⁻¹ * Q1)) := by
          rw [div_eq_mul_inv]; ring
      _ = P * (((((α + (m : ℝ) : ℝ) : ℂ) ^ m) * (((α + (m : ℝ) : ℝ) : ℂ) ^ m)⁻¹) *
            (G0⁻¹ * Q0)) := by rw [hstep']; ring
      _ = P * Q0 / G0 := by
          rw [mul_inv_cancel₀ hpow_ne, one_mul, div_eq_mul_inv]; ring
  have hB0_snd : (B₀ 0).2 = α + (m : ℝ) := rfl
  have hfw_eq : (((α + (m : ℝ) : ℝ) : ℂ) ^ m) *
        Complex.foxWright A_lhs B_lhs (c_w * ((z ^ (B₀ 0).2 : ℝ) : ℂ)) =
      Complex.foxWright (A_rhs ∘ shiftLastToZero (n + m)) B₀
        (c_w * ((z ^ (α + (m : ℝ)) : ℝ) : ℂ)) := by
    rw [Complex.foxWright_def, Complex.foxWright_def, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    rw [hB0_snd, ← mul_assoc, hterm_eq j]
  rw [hlhs_fun, hlhs]
  have hrhs' : ((z ^ m : ℝ) : ℂ) * eulerCauchyOp n a
        (fun t : ℝ ↦ (t ^ (b₀ - 1)) • Complex.foxWright A_perm B₀
          (c_w * ((t ^ (B₀ 0).2 : ℝ) : ℂ))) z =
      (a_top : ℂ) * (((α + (m : ℝ) : ℝ) : ℂ) ^ n) * ((z ^ (α + (m : ℝ) - (k : ℝ)) : ℝ) : ℂ) *
        Complex.foxWright (A_rhs ∘ shiftLastToZero (n + m)) B₀
          (c_w * ((z ^ (α + (m : ℝ)) : ℝ) : ℂ)) := by
    rwa [← hlhs_fun]
  rw [hrhs']
  have hcw_eq : c_w ^ 1 = (a_top : ℂ) * (((α + (m : ℝ) : ℝ) : ℂ) ^ n) *
      (((α + (m : ℝ) : ℝ) : ℂ) ^ m) := by
    dsimp only [c_w]
    rw [pow_one, pow_add]
    push_cast
    ring
  have hz_exp_lhs : b₀ + (1 : ℕ) * (B₀ 0).2 - 1 - α = α + (m : ℝ) - (k : ℝ) := by
    rw [hB0_snd]; dsimp only [b₀]; ring
  rw [hcw_eq, hz_exp_lhs]
  have h_lhs_fw : Complex.foxWright
      (Fin.cons (1, 1) fun i ↦
        ((A_perm i.succ).1 + (1 : ℕ) * ((A_perm i.succ).2 : ℂ), (A_perm i.succ).2))
      (Fin.cons (((b₀ + (1 : ℕ) * (B₀ 0).2 - α : ℝ) : ℂ), (B₀ 0).2)
        fun j ↦ ((B₀ j.succ).1 + (1 : ℕ) * ((B₀ j.succ).2 : ℂ), (B₀ j.succ).2))
      (c_w * ((z ^ (B₀ 0).2 : ℝ) : ℂ)) =
      Complex.foxWright A_lhs B_lhs (c_w * ((z ^ (B₀ 0).2 : ℝ) : ℂ)) := by
    congr 1
    · ext i <;> simp [A_lhs]
    · ext j
      · refine Fin.cases ?_ (fun j₀ ↦ j₀.elim0) j
        simp [B_lhs]
      · refine Fin.cases ?_ (fun j₀ ↦ j₀.elim0) j
        simp [B_lhs]
  rw [h_lhs_fw]
  calc ((a_top : ℂ) * (((α + (m : ℝ) : ℝ) : ℂ) ^ n) * (((α + (m : ℝ) : ℝ) : ℂ) ^ m)) *
        ((z ^ (α + (m : ℝ) - (k : ℝ)) : ℝ) : ℂ) *
        Complex.foxWright A_lhs B_lhs (c_w * ((z ^ (B₀ 0).2 : ℝ) : ℂ))
      = (a_top : ℂ) * (((α + (m : ℝ) : ℝ) : ℂ) ^ n) *
          ((z ^ (α + (m : ℝ) - (k : ℝ)) : ℝ) : ℂ) *
          ((((α + (m : ℝ) : ℝ) : ℂ) ^ m) *
            Complex.foxWright A_lhs B_lhs (c_w * ((z ^ (B₀ 0).2 : ℝ) : ℂ))) := by ring
    _ = (a_top : ℂ) * (((α + (m : ℝ) : ℝ) : ℂ) ^ n) *
          ((z ^ (α + (m : ℝ) - (k : ℝ)) : ℝ) : ℂ) *
          Complex.foxWright (A_rhs ∘ shiftLastToZero (n + m)) B₀
            (c_w * ((z ^ (α + (m : ℝ)) : ℝ) : ℂ)) := by rw [hfw_eq]

/-- Riemann–Liouville integrability of `eulerCauchyWrightMode α m n a_top s k` of order
`⌊α⌋₊ + 1 - α` on $(0, y)$ whenever $\alpha > n$ and $k < 1 + \alpha$. -/
theorem eulerCauchyWrightMode_riemannLiouvilleIntegrable {α : ℝ} {n m k : ℕ}
    (hα : (n : ℝ) < α) (a_top : ℝ) (s : Fin n → ℂ) (hk_lt : (k : ℝ) < 1 + α) (y : ℝ) :
    RiemannLiouvilleIntegrable ((⌊α⌋₊ + 1 : ℕ) - α) 0
      (eulerCauchyWrightMode α m n a_top s k) y := by
  have hα_pos : 0 < α := lt_of_le_of_lt (Nat.cast_nonneg n) hα
  have hαm : 0 < α + (m : ℝ) := by positivity
  let c_w : ℂ := ((a_top * (α + (m : ℝ)) ^ (m + n) : ℝ) : ℂ)
  let B₀ : Fin 1 → ℂ × ℝ := ![(((1 + α - (k : ℝ) : ℝ) : ℂ), α + (m : ℝ))]
  let A₀ := eulerCauchyWrightUpperPairs α m n s k
  let b₀ : ℝ := 1 + α - (k : ℝ)
  have hb₀ : 0 < b₀ := by dsimp only [b₀]; linarith
  have hν : 0 < ((⌊α⌋₊ + 1 : ℕ) : ℝ) - α := by
    have := Nat.lt_floor_add_one α
    push_cast
    linarith
  have hfun : eulerCauchyWrightMode α m n a_top s k =
      fun t : ℝ ↦ (t ^ (b₀ - 1)) • Complex.foxWright A₀ B₀
        (c_w * ((t ^ (B₀ 0).2 : ℝ) : ℂ)) :=
    eulerCauchyWrightMode_eq_rpow_smul_foxWright α m n a_top s k
  rw [hfun]
  exact Complex.riemannLiouvilleIntegrable_rpow_smul_foxWright A₀ B₀
    (eulerCauchyWright_ha α m n s k) (eulerCauchyWright_hb hα m k)
    (eulerCauchyWright_index hα m s k) hb₀ hν c_w y

/-- Smoothness ($C^\infty$) of the Riemann–Liouville fractional integral of order `⌊α⌋₊ + 1 - α`
of `eulerCauchyWrightMode α m n a_top s k` on $(0, \infty)$ whenever $\alpha > n$ and
$k < 1 + \alpha$. -/
theorem eulerCauchyWrightMode_contDiffOn_riemannLiouvilleIntegral {α : ℝ} {n m k : ℕ}
    (hα : (n : ℝ) < α) (a_top : ℝ) (s : Fin n → ℂ) (hk_lt : (k : ℝ) < 1 + α) :
    ContDiffOn ℝ ∞
      (riemannLiouvilleIntegral ((⌊α⌋₊ + 1 : ℕ) - α) 0
        (eulerCauchyWrightMode α m n a_top s k)) (Set.Ioi 0) := by
  have hα_pos : 0 < α := lt_of_le_of_lt (Nat.cast_nonneg n) hα
  have hαm : 0 < α + (m : ℝ) := by positivity
  let c_w : ℂ := ((a_top * (α + (m : ℝ)) ^ (m + n) : ℝ) : ℂ)
  let B₀ : Fin 1 → ℂ × ℝ := ![(((1 + α - (k : ℝ) : ℝ) : ℂ), α + (m : ℝ))]
  let A_perm := eulerCauchyWrightUpperPairs α m n s k ∘ shiftLastToZero (n + m)
  let b₀ : ℝ := 1 + α - (k : ℝ)
  have hb₀ : 0 < b₀ := by dsimp only [b₀]; linarith
  have hN : α < ((⌊α⌋₊ + 1 : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one α
    push_cast
    linarith
  have ha0 : A_perm 0 = (1, 1) := eulerCauchyWrightUpperPairs_perm_zero α m n s k
  have ha_perm : ∀ i, 0 < (A_perm i).2 := fun i ↦ eulerCauchyWright_ha α m n s k _
  have hΔ_perm : -1 < Complex.foxWrightIndex A_perm B₀ := eulerCauchyWright_perm_index hα m s k
  have hfun : eulerCauchyWrightMode α m n a_top s k =
      fun t : ℝ ↦ (t ^ (b₀ - 1)) • Complex.foxWright A_perm B₀
        (c_w * ((t ^ (B₀ 0).2 : ℝ) : ℂ)) :=
    eulerCauchyWrightMode_eq_rpow_smul_foxWright_perm α m n a_top s k
  rw [hfun]
  exact Complex.contDiffOn_riemannLiouvilleIntegral_rpow_smul_foxWright A_perm B₀
    ha_perm (eulerCauchyWright_hb hα m k) ha0 (b₀ := b₀) rfl hb₀ hΔ_perm hN c_w

/-- Superposition over `k ∈ Finset.Icc 1 ⌈α⌉₊` solves the fractional Euler–Cauchy equation on
$(0, \infty)$ for all $\alpha > n$ (including integer $\alpha \in \mathbb{N}$ and $n = 0$). -/
theorem eulerCauchyWright_Icc_ceil_solves_ode {n m : ℕ} {α : ℝ} (hα : (n : ℝ) < α)
    (a : Fin (n + 1) → ℝ) (a_top : ℝ) (s : Fin n → ℂ)
    (hfact : (Polynomial.eulerCauchyCharPoly n a).map Complex.ofRealHom =
      Polynomial.C (a_top : ℂ) * ∏ i : Fin n, (Polynomial.X - Polynomial.C (s i)))
    (hs_pole : ∀ k ∈ Finset.Icc 1 ⌈α⌉₊, ∀ (i : Fin n) (r : ℕ),
      (((α - (k : ℝ) : ℝ) : ℂ) - s i) / ((α + (m : ℝ) : ℝ) : ℂ) + (r : ℂ) ≠ 0)
    (c : ℕ → ℂ) {z : ℝ} (hz : 0 < z) :
    MeasureTheory.riemannLiouvilleDerivOrder (⌊α⌋₊ + 1) α 0
        (fun t ↦ ∑ k ∈ Finset.Icc 1 ⌈α⌉₊, c k * eulerCauchyWrightMode α m n a_top s k t) z =
      ((z ^ m : ℝ) : ℂ) * eulerCauchyOp n a
        (fun t ↦ ∑ k ∈ Finset.Icc 1 ⌈α⌉₊, c k * eulerCauchyWrightMode α m n a_top s k t) z := by
  have hα_pos : 0 < α := lt_of_le_of_lt (Nat.cast_nonneg n) hα
  have hk_bounds : ∀ k ∈ Finset.Icc 1 ⌈α⌉₊, 1 ≤ k ∧ (k : ℝ) < 1 + α := fun k hk ↦ by
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
    refine ⟨hk1, ?_⟩
    have hceil : (⌈α⌉₊ : ℝ) < α + 1 := Nat.ceil_lt_add_one hα_pos.le
    have hle : (k : ℝ) ≤ (⌈α⌉₊ : ℝ) := by exact_mod_cast hk2
    linarith
  have hint : ∀ k ∈ Finset.Icc 1 ⌈α⌉₊, ∀ᶠ y in 𝓝 z,
      RiemannLiouvilleIntegrable ((⌊α⌋₊ + 1 : ℕ) - α) 0
        (fun t ↦ c k * eulerCauchyWrightMode α m n a_top s k t) y := fun k hk ↦
    Eventually.of_forall fun y ↦ riemannLiouvilleIntegrable_const_mul (c k)
      (eulerCauchyWrightMode_riemannLiouvilleIntegrable (m := m) hα a_top s (hk_bounds k hk).2 y)
  have hcd_int : ∀ k ∈ Finset.Icc 1 ⌈α⌉₊,
      ContDiffAt ℝ (⌊α⌋₊ + 1)
        (riemannLiouvilleIntegral ((⌊α⌋₊ + 1 : ℕ) - α) 0
          (fun t ↦ c k * eulerCauchyWrightMode α m n a_top s k t)) z := fun k hk ↦ by
    have hfun : riemannLiouvilleIntegral ((⌊α⌋₊ + 1 : ℕ) - α) 0
          (fun t ↦ c k * eulerCauchyWrightMode α m n a_top s k t) =
        fun y ↦ c k * riemannLiouvilleIntegral ((⌊α⌋₊ + 1 : ℕ) - α) 0
          (eulerCauchyWrightMode α m n a_top s k) y :=
      funext (riemannLiouvilleIntegral_const_mul _ 0 (c k) _)
    rw [hfun]
    have hcd_on := eulerCauchyWrightMode_contDiffOn_riemannLiouvilleIntegral (m := m) hα a_top s
      (hk_bounds k hk).2
    exact ((contDiffAt_const (c := c k)).mul (hcd_on.contDiffAt (Ioi_mem_nhds hz))).of_le
      (by norm_cast; exact le_top)
  rw [MeasureTheory.riemannLiouvilleDerivOrder_sum (Finset.Icc 1 ⌈α⌉₊) hint hcd_int]
  have hrhs_sum : eulerCauchyOp n a
        (fun t ↦ ∑ k ∈ Finset.Icc 1 ⌈α⌉₊, c k * eulerCauchyWrightMode α m n a_top s k t) z =
      ∑ k ∈ Finset.Icc 1 ⌈α⌉₊,
        c k * eulerCauchyOp n a (eulerCauchyWrightMode α m n a_top s k) z := by
    simp only [eulerCauchyOp_def]
    have hder : ∀ j : Fin (n + 1),
        iteratedDeriv j.1
          (fun t ↦ ∑ k ∈ Finset.Icc 1 ⌈α⌉₊, c k * eulerCauchyWrightMode α m n a_top s k t) z =
        ∑ k ∈ Finset.Icc 1 ⌈α⌉₊, c k *
          iteratedDeriv j.1 (eulerCauchyWrightMode α m n a_top s k) z := fun j ↦ by
      have hcd_modes : ∀ k ∈ Finset.Icc 1 ⌈α⌉₊,
          ContDiffAt ℝ j.1 (fun t ↦ c k * eulerCauchyWrightMode α m n a_top s k t) z :=
        fun k _ ↦ ((contDiffAt_const (c := c k)).mul
          ((contDiffOn_eulerCauchyWrightMode hα a_top s k).contDiffAt (Ioi_mem_nhds hz))).of_le
          (by norm_cast; exact le_top)
      rw [iteratedDeriv_fun_sum hcd_modes]
      exact Finset.sum_congr rfl fun k _ ↦
        iteratedDeriv_const_mul_field (c k) (eulerCauchyWrightMode α m n a_top s k)
    simp_rw [hder, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hrhs_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [riemannLiouvilleDerivOrder_const_mul,
    eulerCauchyWrightMode_solves_ode hα a a_top s hfact (hk_bounds k hk).1 (hk_bounds k hk).2
      (hs_pole k hk) hz]
  ring

/-- For non-integer $\alpha > n$, `eulerCauchyWrightSol α m n a_top s c` solves the fractional
Euler–Cauchy equation on $(0, \infty)$. -/
theorem eulerCauchyWrightSol_solves_ode {n m : ℕ} {α : ℝ} (hα : (n : ℝ) < α)
    (hα_not_nat : ¬ ∃ N : ℕ, α = N) (a : Fin (n + 1) → ℝ) (a_top : ℝ) (s : Fin n → ℂ)
    (hfact : (Polynomial.eulerCauchyCharPoly n a).map Complex.ofRealHom =
      Polynomial.C (a_top : ℂ) * ∏ i : Fin n, (Polynomial.X - Polynomial.C (s i)))
    (hs_pole : ∀ k ∈ Finset.Icc 1 (⌊α⌋₊ + 1), ∀ (i : Fin n) (r : ℕ),
      (((α - (k : ℝ) : ℝ) : ℂ) - s i) / ((α + (m : ℝ) : ℝ) : ℂ) + (r : ℂ) ≠ 0)
    (c : ℕ → ℂ) {z : ℝ} (hz : 0 < z) :
    MeasureTheory.riemannLiouvilleDerivOrder (⌊α⌋₊ + 1) α 0
        (eulerCauchyWrightSol α m n a_top s c) z =
      ((z ^ m : ℝ) : ℂ) * eulerCauchyOp n a (eulerCauchyWrightSol α m n a_top s c) z := by
  have hα_pos : 0 < α := lt_of_le_of_lt (Nat.cast_nonneg n) hα
  have hceil : ⌈α⌉₊ = ⌊α⌋₊ + 1 := by
    have hfl : (⌊α⌋₊ : ℝ) < α := lt_of_le_of_ne (Nat.floor_le hα_pos.le)
      (fun h ↦ hα_not_nat ⟨⌊α⌋₊, h.symm⟩)
    have hlt : α < ((⌊α⌋₊ + 1 : ℕ) : ℝ) := by
      have := Nat.lt_floor_add_one α
      push_cast; linarith
    exact le_antisymm (Nat.ceil_le.mpr hlt.le) (Nat.lt_ceil.mpr hfl)
  have hfun : eulerCauchyWrightSol α m n a_top s c =
      fun t ↦ ∑ k ∈ Finset.Icc 1 ⌈α⌉₊, c k * eulerCauchyWrightMode α m n a_top s k t := by
    ext t; rw [eulerCauchyWrightSol_def, hceil]
  rw [hfun]
  rw [← hceil] at hs_pole
  exact eulerCauchyWright_Icc_ceil_solves_ode hα a a_top s hfact hs_pole c hz

/-- Real-valuedness of `eulerCauchyWrightMode α m n a_top s k z` for $z \in \mathbb{R}$ when the
characteristic roots $s$ are closed under complex conjugation via a permutation of `Fin n`. -/
theorem im_eulerCauchyWrightMode_eq_zero_of_conj_perm {α : ℝ} {m n : ℕ} (a_top : ℝ)
    {s : Fin n → ℂ} (hs_conj : ∃ σ : Equiv.Perm (Fin n), ∀ i, s (σ i) = conj (s i))
    (k : ℕ) (z : ℝ) :
    (eulerCauchyWrightMode α m n a_top s k z).im = 0 := by
  obtain ⟨σ, hσ⟩ := hs_conj
  let A := eulerCauchyWrightUpperPairs α m n s k
  let B : Fin 1 → ℂ × ℝ := ![(((1 + α - (k : ℝ) : ℝ) : ℂ), α + (m : ℝ))]
  let σ_pre : Equiv.Perm (Fin (n + m)) :=
    finSumFinEquiv.symm.trans ((σ.sumCongr (Equiv.refl (Fin m))).trans finSumFinEquiv)
  let σ' : Equiv.Perm (Fin ((n + m) + 1)) :=
    { toFun := Fin.lastCases (Fin.last (n + m)) fun i ↦ (σ_pre i).castSucc
      invFun := Fin.lastCases (Fin.last (n + m)) fun i ↦ (σ_pre.symm i).castSucc
      left_inv := fun i ↦ by
        refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
      right_inv := fun i ↦ by
        refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp }
  have hA_conj : ∀ i : Fin ((n + m) + 1), A (σ' i) = (conj (A i).1, (A i).2) := by
    intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have hσ_last : σ' (Fin.last (n + m)) = Fin.last (n + m) := by simp [σ']
      rw [hσ_last]
      simp [A, eulerCauchyWrightUpperPairs_apply, eulerCauchyWrightUpperA_def]
    · have hσ_succ : σ' j.castSucc = (σ_pre j).castSucc := by simp [σ']
      rw [hσ_succ]
      refine Fin.addCases (fun i₀ ↦ ?_) (fun i₁ ↦ ?_) j
      · have hpre : σ_pre (Fin.castAdd m i₀) = Fin.castAdd m (σ i₀) := by
          simp [σ_pre, finSumFinEquiv_apply_left]
        rw [hpre]
        simp only [A, eulerCauchyWrightUpperPairs_apply, eulerCauchyWrightUpperA_def,
          Fin.snoc_castSucc, Fin.append_left, hσ i₀]
        ext <;> simp [map_div₀, map_sub]
      · have hpre : σ_pre (Fin.natAdd n i₁) = Fin.natAdd n i₁ := by
          simp [σ_pre, finSumFinEquiv_apply_right]
        rw [hpre]
        simp only [A, eulerCauchyWrightUpperPairs_apply, eulerCauchyWrightUpperA_def,
          Fin.snoc_castSucc, Fin.append_right]
        ext <;> simp
  have hB_conj : ∀ j : Fin 1, conj (B j).1 = (B j).1 := fun j ↦ by
    fin_cases j; simp [B]
  let x : ℝ := a_top * (α + (m : ℝ)) ^ (m + n) * z ^ (α + (m : ℝ))
  have hconj_fw : conj (Complex.foxWright A B (x : ℂ)) = Complex.foxWright A B (x : ℂ) := by
    rw [Complex.foxWright_def, Complex.conj_tsum]
    have hterm : ∀ r : ℕ, conj (Complex.foxWrightCoeff A B r * (x : ℂ) ^ r) =
        Complex.foxWrightCoeff (A ∘ σ') B r * (x : ℂ) ^ r := fun r ↦ by
      rw [map_mul, map_pow, Complex.conj_ofReal, Complex.foxWrightCoeff_def,
        Complex.foxWrightCoeff_def, map_div₀, map_mul, map_prod, map_prod, map_natCast]
      simp only [← Complex.Gamma_conj, map_add, map_mul, map_natCast, Complex.conj_ofReal]
      refine congr_arg (· * (x : ℂ) ^ r)
        (congr_arg₂ (· / ·) ?_ (congr_arg (· * (r.factorial : ℂ)) ?_))
      · exact Finset.prod_congr rfl fun i _ ↦ by rw [Function.comp_apply, hA_conj i]
      · exact Finset.prod_congr rfl fun j _ ↦ by rw [hB_conj j]
    refine (tsum_congr hterm).trans ?_
    rw [← Complex.foxWright_def, ← Complex.foxWright_def,
      Complex.foxWright_comp_equiv_left σ' A B (x : ℂ)]
  have hfw_im : (Complex.foxWright A B (x : ℂ)).im = 0 := Complex.conj_eq_iff_im.mp hconj_fw
  rw [eulerCauchyWrightMode_def, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  change _ * (Complex.foxWright A B (x : ℂ)).im + 0 * _ = 0
  rw [hfw_im, mul_zero, zero_mul, add_zero]

/-- Real-valuedness of `eulerCauchyWrightSol α m n a_top s (fun k ↦ (c k : ℂ)) z` when `c : ℕ → ℝ`
and the characteristic roots `s` are closed under complex conjugation. -/
theorem im_eulerCauchyWrightSol_eq_zero_of_conj_perm {α : ℝ} {m n : ℕ} (a_top : ℝ)
    {s : Fin n → ℂ} (hs_conj : ∃ σ : Equiv.Perm (Fin n), ∀ i, s (σ i) = conj (s i))
    (c : ℕ → ℝ) (z : ℝ) :
    (eulerCauchyWrightSol α m n a_top s (fun k ↦ (c k : ℂ)) z).im = 0 := by
  rw [eulerCauchyWrightSol_def, Complex.im_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    im_eulerCauchyWrightMode_eq_zero_of_conj_perm a_top hs_conj k z, mul_zero, zero_mul, add_zero]

/-- Real-part ODE theorem for a single `eulerCauchyWrightMode` under conjugate-permuted roots. -/
theorem re_eulerCauchyWrightMode_solves_real_ode {n m : ℕ} {α : ℝ} (hα : (n : ℝ) < α)
    (a : Fin (n + 1) → ℝ) (a_top : ℝ) {s : Fin n → ℂ}
    (hfact : (Polynomial.eulerCauchyCharPoly n a).map Complex.ofRealHom =
      Polynomial.C (a_top : ℂ) * ∏ i : Fin n, (Polynomial.X - Polynomial.C (s i)))
    (hs_conj : ∃ σ : Equiv.Perm (Fin n), ∀ i, s (σ i) = conj (s i))
    {k : ℕ} (hk_ge : 1 ≤ k) (hk_lt : (k : ℝ) < 1 + α)
    (hs_pole : ∀ (i : Fin n) (r : ℕ),
      (((α - (k : ℝ) : ℝ) : ℂ) - s i) / ((α + (m : ℝ) : ℝ) : ℂ) + (r : ℂ) ≠ 0)
    {z : ℝ} (hz : 0 < z) :
    MeasureTheory.riemannLiouvilleDerivOrder (⌊α⌋₊ + 1) α 0
        (fun t ↦ (eulerCauchyWrightMode α m n a_top s k t).re) z =
      z ^ m * realEulerCauchyOp n a
        (fun t ↦ (eulerCauchyWrightMode α m n a_top s k t).re) z :=
  real_ode_of_complex_ode a
    (fun t _ ↦ im_eulerCauchyWrightMode_eq_zero_of_conj_perm a_top hs_conj k t)
    (fun y ↦ eulerCauchyWrightMode_riemannLiouvilleIntegrable (m := m) hα a_top s hk_lt y)
    hz (eulerCauchyWrightMode_solves_ode hα a a_top s hfact hk_ge hk_lt hs_pole hz)

/-- Real-part ODE theorem for the `Finset.Icc 1 ⌈α⌉₊` superposition of `eulerCauchyWrightMode`s
for all $\alpha > n$ (including $\alpha \in \mathbb{N}$). -/
theorem re_eulerCauchyWright_Icc_ceil_solves_real_ode {n m : ℕ} {α : ℝ} (hα : (n : ℝ) < α)
    (a : Fin (n + 1) → ℝ) (a_top : ℝ) {s : Fin n → ℂ}
    (hfact : (Polynomial.eulerCauchyCharPoly n a).map Complex.ofRealHom =
      Polynomial.C (a_top : ℂ) * ∏ i : Fin n, (Polynomial.X - Polynomial.C (s i)))
    (hs_conj : ∃ σ : Equiv.Perm (Fin n), ∀ i, s (σ i) = conj (s i))
    (hs_pole : ∀ k ∈ Finset.Icc 1 ⌈α⌉₊, ∀ (i : Fin n) (r : ℕ),
      (((α - (k : ℝ) : ℝ) : ℂ) - s i) / ((α + (m : ℝ) : ℝ) : ℂ) + (r : ℂ) ≠ 0)
    (c : ℕ → ℝ) {z : ℝ} (hz : 0 < z) :
    MeasureTheory.riemannLiouvilleDerivOrder (⌊α⌋₊ + 1) α 0
        (fun t ↦ (∑ k ∈ Finset.Icc 1 ⌈α⌉₊,
          (c k : ℂ) * eulerCauchyWrightMode α m n a_top s k t).re) z =
      z ^ m * realEulerCauchyOp n a
        (fun t ↦ (∑ k ∈ Finset.Icc 1 ⌈α⌉₊,
          (c k : ℂ) * eulerCauchyWrightMode α m n a_top s k t).re) z := by
  have hα_pos : 0 < α := lt_of_le_of_lt (Nat.cast_nonneg n) hα
  have him : ∀ t > 0, (∑ k ∈ Finset.Icc 1 ⌈α⌉₊,
      (c k : ℂ) * eulerCauchyWrightMode α m n a_top s k t).im = 0 := fun t _ ↦ by
    rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      im_eulerCauchyWrightMode_eq_zero_of_conj_perm a_top hs_conj k t, mul_zero, zero_mul,
      add_zero]
  have hint : ∀ y : ℝ, RiemannLiouvilleIntegrable ((⌊α⌋₊ + 1 : ℕ) - α) 0
      (fun t ↦ ∑ k ∈ Finset.Icc 1 ⌈α⌉₊,
        (c k : ℂ) * eulerCauchyWrightMode α m n a_top s k t) y :=
    fun y ↦ riemannLiouvilleIntegrable_finset_sum (Finset.Icc 1 ⌈α⌉₊) fun k hk ↦ by
      have hk_lt : (k : ℝ) < 1 + α := by
        have hceil : (⌈α⌉₊ : ℝ) < α + 1 := Nat.ceil_lt_add_one hα_pos.le
        have hle : (k : ℝ) ≤ (⌈α⌉₊ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
        linarith
      exact riemannLiouvilleIntegrable_const_mul (c k : ℂ)
        (eulerCauchyWrightMode_riemannLiouvilleIntegrable (m := m) hα a_top s hk_lt y)
  exact real_ode_of_complex_ode a him hint hz
    (eulerCauchyWright_Icc_ceil_solves_ode hα a a_top s hfact hs_pole (fun k ↦ (c k : ℂ)) hz)

/-- Real-part ODE theorem for `eulerCauchyWrightSol` when $\alpha > n$ and
$\alpha \notin \mathbb{N}$ with real coefficients $c : \mathbb{N} \to \mathbb{R}$ and
conjugate-permuted roots $s$. -/
theorem re_eulerCauchyWrightSol_solves_real_ode {n m : ℕ} {α : ℝ} (hα : (n : ℝ) < α)
    (hα_not_nat : ¬ ∃ N : ℕ, α = N) (a : Fin (n + 1) → ℝ) (a_top : ℝ) {s : Fin n → ℂ}
    (hfact : (Polynomial.eulerCauchyCharPoly n a).map Complex.ofRealHom =
      Polynomial.C (a_top : ℂ) * ∏ i : Fin n, (Polynomial.X - Polynomial.C (s i)))
    (hs_conj : ∃ σ : Equiv.Perm (Fin n), ∀ i, s (σ i) = conj (s i))
    (hs_pole : ∀ k ∈ Finset.Icc 1 (⌊α⌋₊ + 1), ∀ (i : Fin n) (r : ℕ),
      (((α - (k : ℝ) : ℝ) : ℂ) - s i) / ((α + (m : ℝ) : ℝ) : ℂ) + (r : ℂ) ≠ 0)
    (c : ℕ → ℝ) {z : ℝ} (hz : 0 < z) :
    MeasureTheory.riemannLiouvilleDerivOrder (⌊α⌋₊ + 1) α 0
        (fun t ↦ (eulerCauchyWrightSol α m n a_top s (fun k ↦ (c k : ℂ)) t).re) z =
      z ^ m * realEulerCauchyOp n a
        (fun t ↦ (eulerCauchyWrightSol α m n a_top s (fun k ↦ (c k : ℂ)) t).re) z := by
  have hα_pos : 0 < α := lt_of_le_of_lt (Nat.cast_nonneg n) hα
  have hceil : ⌈α⌉₊ = ⌊α⌋₊ + 1 := by
    have hfl : (⌊α⌋₊ : ℝ) < α := lt_of_le_of_ne (Nat.floor_le hα_pos.le)
      (fun h ↦ hα_not_nat ⟨⌊α⌋₊, h.symm⟩)
    have hlt : α < ((⌊α⌋₊ + 1 : ℕ) : ℝ) := by
      have := Nat.lt_floor_add_one α
      push_cast; linarith
    exact le_antisymm (Nat.ceil_le.mpr hlt.le) (Nat.lt_ceil.mpr hfl)
  have hfun : eulerCauchyWrightSol α m n a_top s (fun k ↦ (c k : ℂ)) =
      fun t ↦ ∑ k ∈ Finset.Icc 1 ⌈α⌉₊, (c k : ℂ) * eulerCauchyWrightMode α m n a_top s k t := by
    ext t; rw [eulerCauchyWrightSol_def, hceil]
  rw [hfun]
  rw [← hceil] at hs_pole
  exact re_eulerCauchyWright_Icc_ceil_solves_real_ode hα a a_top hfact hs_conj hs_pole c hz

end WrightRegime

end Papers.arxiv_2405_07285
