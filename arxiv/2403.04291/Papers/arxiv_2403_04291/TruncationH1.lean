module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fenghua Tong, Yongyong Cai, "Positivity
   preserving and mass conservative projection method for the Poisson-Nernst-Planck equation",
   arXiv:2403.04291, https://arxiv.org/abs/2403.04291. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04291.Grid
public import Papers.arxiv_2403_04291.Continuous
public import Papers.arxiv_2403_04291.Truncation

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete $H^1$ Local Truncation Error for Step 0 of CNFDP2 and Reference Estimates

Spatial backward difference-quotient operators `shiftDiffX` and `shiftDiffY` on `ℝ × ℝ`,
commutation with discrete and continuous differential operators, $C^5_p$ derivative bounds,
$O(h^2)$ discrete gradient truncation bounds for $\Delta_h$ and
$\nabla_h^+ \cdot ((\mathcal{A} w) \nabla_h^- v)$, the first-step $H^1$ local truncation error
bound $\|R_p^0\|_{H^1} + \|R_n^0\|_{H^1} \le C(\tau + h^2)$ under
$C^3([0, T]; C^5_p(\Omega))$ (Section 4, Theorem 4.4 of Tong and Cai, `arXiv:2403.04291`), and
discrete $H^1$ reference-interpolation comparison lemmas.
-/

@[expose] public section

namespace Papers.arxiv_2403_04291

/-! ### 1. Spatial Backward Difference Quotients on `ℝ × ℝ` -/

section ShiftDiff

/-- Continuous backward difference quotient in `x` with step `h`. -/
noncomputable def shiftDiffX (h : ℝ) (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  h⁻¹ * (f q - f (q.1 - h, q.2))
/-- Continuous backward difference quotient in `y` with step `h`. -/
noncomputable def shiftDiffY (h : ℝ) (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  h⁻¹ * (f q - f (q.1, q.2 - h))

theorem shiftDiffX_def (h : ℝ) (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    shiftDiffX h f q = h⁻¹ * (f q - f (q.1 - h, q.2)) := rfl
theorem shiftDiffY_def (h : ℝ) (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    shiftDiffY h f q = h⁻¹ * (f q - f (q.1, q.2 - h)) := rfl

/-- Discrete backward `x`-difference of `I_h f` equals `I_h (shiftDiffX h f)`. -/
theorem diffBwdX_interpGrid_eq {aₗ bₗ L : ℝ} {N : ℕ} [NeZero N] {f : ℝ × ℝ → ℝ}
    (hf : IsBiPeriodic L f) :
    diffBwdX L N (interpGrid aₗ bₗ L N f) = interpGrid aₗ bₗ L N (shiftDiffX (meshSize L N) f) := by
  ext p; rw [diffBwdX_apply, interpGrid_shift_sub_x hf, interpGrid_apply, interpGrid_apply,
    shiftDiffX_def]
/-- Discrete backward `y`-difference of `I_h f` equals `I_h (shiftDiffY h f)`. -/
theorem diffBwdY_interpGrid_eq {aₗ bₗ L : ℝ} {N : ℕ} [NeZero N] {f : ℝ × ℝ → ℝ}
    (hf : IsBiPeriodic L f) :
    diffBwdY L N (interpGrid aₗ bₗ L N f) = interpGrid aₗ bₗ L N (shiftDiffY (meshSize L N) f) := by
  ext p; rw [diffBwdY_apply, interpGrid_shift_sub_y hf, interpGrid_apply, interpGrid_apply,
    shiftDiffY_def]

/-- `shiftDiffX h f` preserves `ContDiff ℝ k`. -/
theorem contDiff_shiftDiffX {k : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ k f) (h : ℝ) :
    ContDiff ℝ k (shiftDiffX h f) :=
  contDiff_const.mul (hf.sub (hf.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)))
/-- `shiftDiffY h f` preserves `ContDiff ℝ k`. -/
theorem contDiff_shiftDiffY {k : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ k f) (h : ℝ) :
    ContDiff ℝ k (shiftDiffY h f) :=
  contDiff_const.mul (hf.sub (hf.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))))

/-- `shiftDiffX h f` preserves bi-periodicity. -/
theorem IsBiPeriodic.shiftDiffX {L : ℝ} {f : ℝ × ℝ → ℝ} (hf : IsBiPeriodic L f) (h : ℝ) :
    IsBiPeriodic L (shiftDiffX h f) :=
  ⟨fun q ↦ by simp only [shiftDiffX_def]; rw [hf.1 q, show q.1 + L - h = q.1 - h + L by ring,
      hf.1 (q.1 - h, q.2)],
   fun q ↦ by simp only [shiftDiffX_def]; rw [hf.2 q, hf.2 (q.1 - h, q.2)]⟩
/-- `shiftDiffY h f` preserves bi-periodicity. -/
theorem IsBiPeriodic.shiftDiffY {L : ℝ} {f : ℝ × ℝ → ℝ} (hf : IsBiPeriodic L f) (h : ℝ) :
    IsBiPeriodic L (shiftDiffY h f) :=
  ⟨fun q ↦ by simp only [shiftDiffY_def]; rw [hf.1 q, hf.1 (q.1, q.2 - h)],
   fun q ↦ by simp only [shiftDiffY_def]; rw [hf.2 q, show q.2 + L - h = q.2 - h + L by ring,
      hf.2 (q.1, q.2 - h)]⟩

private lemma contDiff_sliceX' {k : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ k f) (y : ℝ) :
    ContDiff ℝ k (fun x ↦ f (x, y)) := hf.comp (contDiff_id.prodMk contDiff_const)
private lemma contDiff_sliceY' {k : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ k f) (x : ℝ) :
    ContDiff ℝ k (fun y ↦ f (x, y)) := hf.comp (contDiff_const.prodMk contDiff_id)
private lemma iteratedDeriv_shift_sub {j : ℕ} {g : ℝ → ℝ} (hg : ContDiff ℝ j g) (h x : ℝ) :
    iteratedDeriv j (fun t ↦ h⁻¹ * (g t - g (t - h))) x =
      h⁻¹ * (iteratedDeriv j g x - iteratedDeriv j g (x - h)) := by
  have hgs : ContDiff ℝ j (fun t ↦ g (t - h)) := hg.comp (contDiff_id.sub contDiff_const)
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_sub hg.contDiffAt hgs.contDiffAt,
    show (fun t ↦ g (t - h)) = (fun t ↦ g (t + (-h))) from funext fun t ↦ by rw [sub_eq_add_neg],
    iteratedDeriv_comp_add_const j g (-h)]; dsimp only; rw [← sub_eq_add_neg]

/-- `partialX j` commutes with `shiftDiffX h` on `C^j` functions. -/
theorem partialX_shiftDiffX {j : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ j f) (h : ℝ) :
    partialX j (shiftDiffX h f) = shiftDiffX h (partialX j f) :=
  funext fun q ↦ iteratedDeriv_shift_sub (contDiff_sliceX' hf q.2) h q.1
/-- `partialY j` commutes with `shiftDiffX h` on `C^j` functions. -/
theorem partialY_shiftDiffX {j : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ j f) (h : ℝ) :
    partialY j (shiftDiffX h f) = shiftDiffX h (partialY j f) := funext fun q ↦ by
  rw [partialY_def, shiftDiffX_def, partialY_def, partialY_def]
  change iteratedDeriv j (fun y ↦ h⁻¹ * (f (q.1, y) - f (q.1 - h, y))) q.2 = _
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_sub (contDiff_sliceY' hf q.1).contDiffAt
    (contDiff_sliceY' hf (q.1 - h)).contDiffAt]
/-- `partialX j` commutes with `shiftDiffY h` on `C^j` functions. -/
theorem partialX_shiftDiffY {j : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ j f) (h : ℝ) :
    partialX j (shiftDiffY h f) = shiftDiffY h (partialX j f) := funext fun q ↦ by
  rw [partialX_def, shiftDiffY_def, partialX_def, partialX_def]
  change iteratedDeriv j (fun x ↦ h⁻¹ * (f (x, q.2) - f (x, q.2 - h))) q.1 = _
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_sub (contDiff_sliceX' hf q.2).contDiffAt
    (contDiff_sliceX' hf (q.2 - h)).contDiffAt]
/-- `partialY j` commutes with `shiftDiffY h` on `C^j` functions. -/
theorem partialY_shiftDiffY {j : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ j f) (h : ℝ) :
    partialY j (shiftDiffY h f) = shiftDiffY h (partialY j f) :=
  funext fun q ↦ iteratedDeriv_shift_sub (contDiff_sliceY' hf q.1) h q.2
/-- `laplacian2D` commutes with `shiftDiffX h` on `C^2` functions. -/
theorem laplacian2D_shiftDiffX {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) (h : ℝ) :
    laplacian2D (shiftDiffX h f) = shiftDiffX h (laplacian2D f) := by
  ext q; simp only [laplacian2D_def, partialX_shiftDiffX hf h, partialY_shiftDiffX hf h,
    shiftDiffX_def]; ring
/-- `laplacian2D` commutes with `shiftDiffY h` on `C^2` functions. -/
theorem laplacian2D_shiftDiffY {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) (h : ℝ) :
    laplacian2D (shiftDiffY h f) = shiftDiffY h (laplacian2D f) := by
  ext q; simp only [laplacian2D_def, partialX_shiftDiffY hf h, partialY_shiftDiffY hf h,
    shiftDiffY_def]; ring

private lemma iterDerivWithin_shift_const {T h : ℝ} {u : ℝ → ℝ × ℝ → ℝ} {m : ℕ} (hT : 0 < T)
    (hu : ∀ q, ContDiffOn ℝ m (fun s ↦ u s q) (Set.Icc 0 T)) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (q q' : ℝ × ℝ) : iteratedDerivWithin m (fun s ↦ h⁻¹ * (u s q - u s q')) (Set.Icc 0 T) t =
      h⁻¹ * (partialT T m u t q - partialT T m u t q') := by
  have huniq := uniqueDiffOn_Icc hT
  have hsub := iteratedDerivWithin_add (f := fun s ↦ u s q) (g := -(fun s ↦ u s q'))
    ht huniq ((hu q).contDiffWithinAt ht) ((hu q').neg.contDiffWithinAt ht)
  have hmul : iteratedDerivWithin m (fun s ↦ h⁻¹ * (u s q - u s q')) (Set.Icc 0 T) t =
      h⁻¹ * iteratedDerivWithin m (fun s ↦ u s q - u s q') (Set.Icc 0 T) t :=
    iteratedDerivWithin_const_smul (f := fun s ↦ u s q - u s q')
      ht huniq h⁻¹ (((hu q).sub (hu q')).contDiffWithinAt ht)
  rw [hmul, show (fun s ↦ u s q - u s q') = (fun s ↦ u s q) + -(fun s ↦ u s q') from
      funext fun _ ↦ by simp only [Pi.add_apply, Pi.neg_apply]; ring, hsub,
    iteratedDerivWithin_neg (f := fun s ↦ u s q'), partialT_def, partialT_def, sub_eq_add_neg]
/-- `partialT T m` commutes with `shiftDiffX h` on time-`C^m` functions over `[0, T]`. -/
theorem partialT_shiftDiffX {T h : ℝ} {u : ℝ → ℝ × ℝ → ℝ} {m : ℕ} (hT : 0 < T)
    (hu : ∀ q, ContDiffOn ℝ m (fun s ↦ u s q) (Set.Icc 0 T)) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (q : ℝ × ℝ) :
    partialT T m (fun s ↦ shiftDiffX h (u s)) t q = shiftDiffX h (partialT T m u t) q :=
  iterDerivWithin_shift_const hT hu ht q (q.1 - h, q.2)
/-- `partialT T m` commutes with `shiftDiffY h` on time-`C^m` functions over `[0, T]`. -/
theorem partialT_shiftDiffY {T h : ℝ} {u : ℝ → ℝ × ℝ → ℝ} {m : ℕ} (hT : 0 < T)
    (hu : ∀ q, ContDiffOn ℝ m (fun s ↦ u s q) (Set.Icc 0 T)) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (q : ℝ × ℝ) :
    partialT T m (fun s ↦ shiftDiffY h (u s)) t q = shiftDiffY h (partialT T m u t) q :=
  iterDerivWithin_shift_const hT hu ht q (q.1, q.2 - h)

private lemma abs_shiftDiffX_le_of_partialX_one {g : ℝ × ℝ → ℝ} {h M : ℝ} (hh : 0 < h)
    (hg : ContDiff ℝ 1 g) (hM : ∀ q, |partialX 1 g q| ≤ M) (q) : |shiftDiffX h g q| ≤ M := by
  rw [shiftDiffX_def, ← div_eq_inv_mul, abs_div, abs_of_pos hh, div_le_iff₀ hh]
  simpa [sub_sub_cancel, abs_of_pos hh] using abs_sub_le_mul_of_deriv_bound
    (contDiff_sliceX' hg q.2) (fun x ↦ by simpa [partialX_one] using hM (x, q.2))
    (x₁ := q.1 - h) (x₂ := q.1)
private lemma abs_shiftDiffY_le_of_partialY_one {g : ℝ × ℝ → ℝ} {h M : ℝ} (hh : 0 < h)
    (hg : ContDiff ℝ 1 g) (hM : ∀ q, |partialY 1 g q| ≤ M) (q) : |shiftDiffY h g q| ≤ M := by
  rw [shiftDiffY_def, ← div_eq_inv_mul, abs_div, abs_of_pos hh, div_le_iff₀ hh]
  simpa [sub_sub_cancel, abs_of_pos hh] using abs_sub_le_mul_of_deriv_bound
    (contDiff_sliceY' hg q.1) (fun y ↦ by simpa [partialY_one] using hM (q.1, y))
    (x₁ := q.2 - h) (x₂ := q.2)

/-- Mean-value bound on `|∂_x^j (shiftDiffX h f)|` from `|∂_x^{j+1} f| ≤ M`. -/
theorem abs_partialX_shiftDiffX_le {j : ℕ} {f : ℝ × ℝ → ℝ} {h M : ℝ} (hh : 0 < h)
    (hf : ContDiff ℝ (j + 1) f) (hM : ∀ q, |partialX (j + 1) f q| ≤ M) (q : ℝ × ℝ) :
    |partialX j (shiftDiffX h f) q| ≤ M := by
  rw [partialX_shiftDiffX (hf.of_le (by exact_mod_cast Nat.le_succ j)) h]
  exact abs_shiftDiffX_le_of_partialX_one hh
    (contDiff_partialX hf (m := 1) (k := j) (Nat.add_comm 1 j).le)
    (fun y ↦ by rw [← partialX_succ]; exact hM y) q
/-- Mean-value bound on `|∂_y^j (shiftDiffX h f)|` from `|∂_x ∂_y^j f| ≤ M`. -/
theorem abs_partialY_shiftDiffX_le {j : ℕ} {f : ℝ × ℝ → ℝ} {h M : ℝ} (hh : 0 < h)
    (hf : ContDiff ℝ (j + 1) f) (hM : ∀ q, |partialX 1 (partialY j f) q| ≤ M) (q : ℝ × ℝ) :
    |partialY j (shiftDiffX h f) q| ≤ M := by
  rw [partialY_shiftDiffX (hf.of_le (by exact_mod_cast Nat.le_succ j)) h]
  exact abs_shiftDiffX_le_of_partialX_one hh
    (contDiff_partialY hf (m := 1) (k := j) (Nat.add_comm 1 j).le) hM q
/-- Mean-value bound on `|∂_x^j (shiftDiffY h f)|` from `|∂_y ∂_x^j f| ≤ M`. -/
theorem abs_partialX_shiftDiffY_le {j : ℕ} {f : ℝ × ℝ → ℝ} {h M : ℝ} (hh : 0 < h)
    (hf : ContDiff ℝ (j + 1) f) (hM : ∀ q, |partialY 1 (partialX j f) q| ≤ M) (q : ℝ × ℝ) :
    |partialX j (shiftDiffY h f) q| ≤ M := by
  rw [partialX_shiftDiffY (hf.of_le (by exact_mod_cast Nat.le_succ j)) h]
  exact abs_shiftDiffY_le_of_partialY_one hh
    (contDiff_partialX hf (m := 1) (k := j) (Nat.add_comm 1 j).le) hM q
/-- Mean-value bound on `|∂_y^j (shiftDiffY h f)|` from `|∂_y^{j+1} f| ≤ M`. -/
theorem abs_partialY_shiftDiffY_le {j : ℕ} {f : ℝ × ℝ → ℝ} {h M : ℝ} (hh : 0 < h)
    (hf : ContDiff ℝ (j + 1) f) (hM : ∀ q, |partialY (j + 1) f q| ≤ M) (q : ℝ × ℝ) :
    |partialY j (shiftDiffY h f) q| ≤ M := by
  rw [partialY_shiftDiffY (hf.of_le (by exact_mod_cast Nat.le_succ j)) h]
  exact abs_shiftDiffY_le_of_partialY_one hh
    (contDiff_partialY hf (m := 1) (k := j) (Nat.add_comm 1 j).le)
    (fun y ↦ by rw [← partialY_succ]; exact hM y) q

end ShiftDiff

/-! ### 2. Commutation and $O(h^2)$ Bounds for Discrete Gradients of Spatial Operators -/

section DiscreteGradOperators

/-- `diffBwdX` commutes with `laplacianH`. -/
theorem diffBwdX_laplacianH_comm (L : ℝ) (N : ℕ) [NeZero N] (u : GridFun N) :
    diffBwdX L N (laplacianH L N u) = laplacianH L N (diffBwdX L N u) := by
  rw [laplacianH_eq_diffFwdX_diffBwdX_add, laplacianH_eq_diffFwdX_diffBwdX_add,
    diffBwdX_add, ← diffFwdX_diffBwdX_comm, diffBwdX_diffFwdY_comm, diffBwdX_diffBwdY_comm]
/-- `diffBwdY` commutes with `laplacianH`. -/
theorem diffBwdY_laplacianH_comm (L : ℝ) (N : ℕ) [NeZero N] (u : GridFun N) :
    diffBwdY L N (laplacianH L N u) = laplacianH L N (diffBwdY L N u) := by
  rw [laplacianH_eq_diffFwdX_diffBwdX_add, laplacianH_eq_diffFwdX_diffBwdX_add,
    diffBwdY_add, ← diffFwdX_diffBwdY_comm, ← diffBwdX_diffBwdY_comm, ← diffFwdY_diffBwdY_comm]

private lemma isBiPeriodic_laplacian2D {L : ℝ} {f : ℝ × ℝ → ℝ} (hper : IsBiPeriodic L f) :
    IsBiPeriodic L (laplacian2D f) := (hper.partialX 2).add (hper.partialY 2)
private lemma isBiPeriodic_divGrad2D {L : ℝ} {w v : ℝ × ℝ → ℝ}
    (hw : IsBiPeriodic L w) (hv : IsBiPeriodic L v) : IsBiPeriodic L (divGrad2D w v) := by
  rw [show divGrad2D w v = fun q ↦ partialX 1 (fun q' ↦ w q' * partialX 1 v q') q +
      partialY 1 (fun q' ↦ w q' * partialY 1 v q') q from
    funext fun q ↦ by rw [divGrad2D_def, partialX_one, partialY_one]]
  exact ((hw.mul (hv.partialX 1)).partialX 1).add ((hw.mul (hv.partialY 1)).partialY 1)

/-- Pointwise `diffBwdX` truncation error for `laplacianH` on `C^5_p` functions. -/
theorem abs_diffBwdX_laplacianH_interpGrid_sub_le {aₗ bₗ L Mx5 Mxy4 : ℝ} {N : ℕ} [NeZero N]
    {f : ℝ × ℝ → ℝ} (hL : 0 < L) (hf : ContDiff ℝ 5 f) (hper : IsBiPeriodic L f)
    (hMx5 : ∀ q, |partialX 5 f q| ≤ Mx5) (hMxy4 : ∀ q, |partialX 1 (partialY 4 f) q| ≤ Mxy4)
    (p : ZMod N × ZMod N) :
    |diffBwdX L N (laplacianH L N (interpGrid aₗ bₗ L N f)) p -
        diffBwdX L N (interpGrid aₗ bₗ L N (laplacian2D f)) p| ≤
      ((Mx5 + Mxy4) / 12) * (meshSize L N) ^ 2 := by
  have hh : 0 < meshSize L N := meshSize_pos hL
  rw [diffBwdX_laplacianH_comm, diffBwdX_interpGrid_eq hper,
    diffBwdX_interpGrid_eq (isBiPeriodic_laplacian2D hper),
    ← laplacian2D_shiftDiffX (hf.of_le (by norm_num))]; simp only [interpGrid_apply]
  exact abs_laplacianH_interpGrid_sub_le hL (contDiff_shiftDiffX (hf.of_le (by norm_num)) _)
    (hper.shiftDiffX _) (abs_partialX_shiftDiffX_le (j := 4) hh hf hMx5)
    (abs_partialY_shiftDiffX_le (j := 4) hh hf hMxy4) p
/-- Pointwise `diffBwdY` truncation error for `laplacianH` on `C^5_p` functions. -/
theorem abs_diffBwdY_laplacianH_interpGrid_sub_le {aₗ bₗ L Myx4 My5 : ℝ} {N : ℕ} [NeZero N]
    {f : ℝ × ℝ → ℝ} (hL : 0 < L) (hf : ContDiff ℝ 5 f) (hper : IsBiPeriodic L f)
    (hMyx4 : ∀ q, |partialY 1 (partialX 4 f) q| ≤ Myx4) (hMy5 : ∀ q, |partialY 5 f q| ≤ My5)
    (p : ZMod N × ZMod N) :
    |diffBwdY L N (laplacianH L N (interpGrid aₗ bₗ L N f)) p -
        diffBwdY L N (interpGrid aₗ bₗ L N (laplacian2D f)) p| ≤
      ((Myx4 + My5) / 12) * (meshSize L N) ^ 2 := by
  have hh : 0 < meshSize L N := meshSize_pos hL
  rw [diffBwdY_laplacianH_comm, diffBwdY_interpGrid_eq hper,
    diffBwdY_interpGrid_eq (isBiPeriodic_laplacian2D hper),
    ← laplacian2D_shiftDiffY (hf.of_le (by norm_num))]; simp only [interpGrid_apply]
  exact abs_laplacianH_interpGrid_sub_le hL (contDiff_shiftDiffY (hf.of_le (by norm_num)) _)
    (hper.shiftDiffY _) (abs_partialX_shiftDiffY_le (j := 4) hh hf hMyx4)
    (abs_partialY_shiftDiffY_le (j := 4) hh hf hMy5) p

private noncomputable def diffBwdA (isY : Bool) (L : ℝ) (N : ℕ) [NeZero N] :
    GridFun N → GridFun N := if isY then diffBwdY L N else diffBwdX L N
private noncomputable def shiftDiffA (isY : Bool) (h : ℝ) : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ :=
  if isY then shiftDiffY h else shiftDiffX h
private def prevA (isY : Bool) {N : ℕ} (p : ZMod N × ZMod N) : ZMod N × ZMod N :=
  if isY then (p.1 - 1, p.2) else (p.1, p.2 - 1)
private noncomputable def avg4A (dir : Bool) {N : ℕ} (u : GridFun N) (p : ZMod N × ZMod N) : ℝ :=
  if dir then (u (p.1 + 1, p.2) + 2 * u p + u (p.1 - 1, p.2)) / 4
  else (u (p.1, p.2 + 1) + 2 * u p + u (p.1, p.2 - 1)) / 4
private noncomputable def cd1A (dir : Bool) (L : ℝ) (N : ℕ) (u : GridFun N)
    (p : ZMod N × ZMod N) : ℝ :=
  (if dir then u (p.1 + 1, p.2) - u (p.1 - 1, p.2) else u (p.1, p.2 + 1) - u (p.1, p.2 - 1)) /
    (2 * meshSize L N)
private noncomputable def cd2A (dir : Bool) (L : ℝ) (N : ℕ) (u : GridFun N)
    (p : ZMod N × ZMod N) : ℝ :=
  (if dir then u (p.1 + 1, p.2) - 2 * u p + u (p.1 - 1, p.2)
    else u (p.1, p.2 + 1) - 2 * u p + u (p.1, p.2 - 1)) / (meshSize L N) ^ 2
private noncomputable def partialA (dir : Bool) (k : ℕ) (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  if dir then partialY k f else partialX k f

private lemma divAvgGrad_eq_stencils {L : ℝ} {N : ℕ} [NeZero N] (hL : 0 < L) (w v : GridFun N) (p) :
    divAvgGrad L N w v p = avg4A false w p * cd2A false L N v p +
      cd1A false L N v p * cd1A false L N w p + avg4A true w p * cd2A true L N v p +
      cd1A true L N v p * cd1A true L N w p := by
  rw [divAvgGrad_def]; unfold avg4A cd1A cd2A; rw [Pi.add_apply, diffFwdX_apply, diffFwdY_apply]
  simp only [Bool.false_eq_true, ↓reduceIte, avgX_apply, avgY_apply, diffBwdX_apply, diffBwdY_apply,
    add_sub_cancel_right]; field_simp [meshSize_ne_zero hL]; ring
private lemma diffBwdA_add (isY : Bool) {L : ℝ} {N : ℕ} [NeZero N] (u₁ u₂ : GridFun N) (p) :
    diffBwdA isY L N (u₁ + u₂) p = diffBwdA isY L N u₁ p + diffBwdA isY L N u₂ p := by
  cases isY <;> simp [diffBwdA, diffBwdX_add, diffBwdY_add]
private lemma diffBwdA_sub (isY : Bool) {L : ℝ} {N : ℕ} [NeZero N] (u₁ u₂ : GridFun N) (p) :
    diffBwdA isY L N (u₁ - u₂) p = diffBwdA isY L N u₁ p - diffBwdA isY L N u₂ p := by
  cases isY <;> simp [diffBwdA, diffBwdX_sub, diffBwdY_sub]
private lemma diffBwdA_smul (isY : Bool) {L : ℝ} {N : ℕ} [NeZero N] (c : ℝ) (u : GridFun N) (p) :
    diffBwdA isY L N (c • u) p = c * diffBwdA isY L N u p := by
  cases isY <;> simp [diffBwdA, diffBwdX_smul, diffBwdY_smul]
private lemma diffBwdA_prod (isY : Bool) {L : ℝ} {N : ℕ} [NeZero N] (a b : GridFun N) (p) :
    diffBwdA isY L N (fun r ↦ a r * b r) p =
      a p * diffBwdA isY L N b p + diffBwdA isY L N a p * b (prevA isY p) := by
  cases isY <;> simp only [diffBwdA, prevA, Bool.false_eq_true, ↓reduceIte, diffBwdX_apply,
    diffBwdY_apply] <;> ring
private lemma diffBwdA_prod_sub (isY : Bool) {L : ℝ} {N : ℕ} [NeZero N] (a a₀ b b₀ : GridFun N)
    (p) : diffBwdA isY L N (fun r ↦ a r * b r - a₀ r * b₀ r) p =
      (a p - a₀ p) * diffBwdA isY L N b p + a₀ p * diffBwdA isY L N (b - b₀) p +
      diffBwdA isY L N (a - a₀) p * b (prevA isY p) +
      diffBwdA isY L N a₀ p * (b (prevA isY p) - b₀ (prevA isY p)) := by
  cases isY <;> simp only [diffBwdA, prevA, Bool.false_eq_true, ↓reduceIte, diffBwdX_apply,
    diffBwdY_apply, Pi.sub_apply] <;> ring
private lemma diffBwdA_interpGrid (isY : Bool) {aₗ bₗ L : ℝ} {N : ℕ} [NeZero N] {f : ℝ × ℝ → ℝ}
    (hf : IsBiPeriodic L f) : diffBwdA isY L N (interpGrid aₗ bₗ L N f) =
      interpGrid aₗ bₗ L N (shiftDiffA isY (meshSize L N) f) := by
  cases isY; · exact diffBwdX_interpGrid_eq hf
  · exact diffBwdY_interpGrid_eq hf
private lemma diffBwdA_laplacianH (isY : Bool) (L : ℝ) (N : ℕ) [NeZero N] (u : GridFun N) :
    diffBwdA isY L N (laplacianH L N u) = laplacianH L N (diffBwdA isY L N u) := by
  cases isY; · exact diffBwdX_laplacianH_comm L N u
  · exact diffBwdY_laplacianH_comm L N u
private lemma diffBwdA_stencils (isY dir : Bool) {L : ℝ} {N : ℕ} [NeZero N] (u : GridFun N) :
    diffBwdA isY L N (avg4A dir u) = avg4A dir (diffBwdA isY L N u) ∧
    diffBwdA isY L N (cd1A dir L N u) = cd1A dir L N (diffBwdA isY L N u) ∧
    diffBwdA isY L N (cd2A dir L N u) = cd2A dir L N (diffBwdA isY L N u) := by
  cases isY <;> cases dir <;> refine ⟨?_, ?_, ?_⟩ <;> ext ⟨j, i⟩ <;>
    simp only [diffBwdA, avg4A, cd1A, cd2A, Bool.false_eq_true, ↓reduceIte, diffBwdX_apply,
      diffBwdY_apply, add_sub_cancel_right, sub_add_cancel] <;> ring
private lemma shiftDiffA_contDiff (isY : Bool) {k : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ k f)
    (h : ℝ) : ContDiff ℝ k (shiftDiffA isY h f) := by
  cases isY; · exact contDiff_shiftDiffX hf h
  · exact contDiff_shiftDiffY hf h
private lemma shiftDiffA_per (isY : Bool) {L : ℝ} {f : ℝ × ℝ → ℝ} (hf : IsBiPeriodic L f)
    (h : ℝ) : IsBiPeriodic L (shiftDiffA isY h f) := by
  cases isY; · exact hf.shiftDiffX h
  · exact hf.shiftDiffY h
private lemma partialA_shiftDiffA (dir isY : Bool) {j : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ j f)
    (h : ℝ) : partialA dir j (shiftDiffA isY h f) = shiftDiffA isY h (partialA dir j f) := by
  cases dir <;> cases isY
  · exact partialX_shiftDiffX hf h
  · exact partialX_shiftDiffY hf h
  · exact partialY_shiftDiffX hf h
  · exact partialY_shiftDiffY hf h
private lemma partialA_per (dir : Bool) {L : ℝ} {f : ℝ × ℝ → ℝ} (hf : IsBiPeriodic L f) (j : ℕ) :
    IsBiPeriodic L (partialA dir j f) := by
  cases dir; · exact hf.partialX j
  · exact hf.partialY j
private lemma laplacian2D_shiftDiffA (isY : Bool) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (h : ℝ) : laplacian2D (shiftDiffA isY h f) = shiftDiffA isY h (laplacian2D f) := by
  cases isY; · exact laplacian2D_shiftDiffX hf h
  · exact laplacian2D_shiftDiffY hf h
private lemma abs_avg4A_le (dir : Bool) {aₗ bₗ L M : ℝ} {N : ℕ} [NeZero N] {f : ℝ × ℝ → ℝ}
    (hper : IsBiPeriodic L f) (hM : ∀ q, |f q| ≤ M) (p : ZMod N × ZMod N) :
    |avg4A dir (interpGrid aₗ bₗ L N f) p| ≤ M := by
  have htri : ∀ a b c : ℝ, |a| ≤ M → |b| ≤ M → |c| ≤ M → |(a + 2 * b + c) / 4| ≤ M := by
    intro a b c ha hb hc; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h2 := abs_add_le a (2 * b); rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
    linarith [abs_add_le (a + 2 * b) c]
  cases dir <;> simp only [avg4A, Bool.false_eq_true, ↓reduceIte, interpGrid_shift_add_x hper,
    interpGrid_shift_sub_x hper, interpGrid_shift_add_y hper, interpGrid_shift_sub_y hper,
    interpGrid_apply] <;> exact htri _ _ _ (hM _) (hM _) (hM _)
private lemma abs_cd1_1d_le {g : ℝ → ℝ} {h M : ℝ} (hh : 0 < h) (hg : ContDiff ℝ 1 g)
    (hM : ∀ x, |deriv g x| ≤ M) (x : ℝ) : |(g (x + h) - g (x - h)) / (2 * h)| ≤ M := by
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * h),
    div_le_iff₀ (by positivity : (0 : ℝ) < 2 * h)]
  have h1 := abs_sub_le_mul_of_deriv_bound hg hM (x₁ := x - h) (x₂ := x + h)
  rwa [show x + h - (x - h) = 2 * h by ring, abs_of_pos (by positivity : (0 : ℝ) < 2 * h)] at h1
private lemma abs_cd12A_le (dir : Bool) {aₗ bₗ L M : ℝ} {N : ℕ} [NeZero N] {f : ℝ × ℝ → ℝ}
    (hL : 0 < L) (hf : ContDiff ℝ 2 f) (hper : IsBiPeriodic L f)
    (hM : ∀ j, 1 ≤ j → j ≤ 2 → ∀ q, |partialA dir j f q| ≤ M) (p) :
    |cd1A dir L N (interpGrid aₗ bₗ L N f) p| ≤ M ∧
      |cd2A dir L N (interpGrid aₗ bₗ L N f) p| ≤ M := by
  have hh := meshSize_pos (N := N) hL; set q := gridPoint aₗ bₗ L N p; cases dir
  · simp only [cd1A, cd2A, Bool.false_eq_true, ↓reduceIte, interpGrid_shift_add_x hper,
      interpGrid_shift_sub_x hper, interpGrid_apply]
    exact ⟨abs_cd1_1d_le hh ((contDiff_sliceX' hf q.2).of_le one_le_two)
        (fun x ↦ by simpa [partialA, partialX_one] using hM 1 le_rfl one_le_two (x, q.2)) q.1,
      abs_centerDiff2_le_of_deriv2_bound (contDiff_sliceX' hf q.2) hh
        (fun x ↦ hM 2 one_le_two le_rfl (x, q.2)) q.1⟩
  · simp only [cd1A, cd2A, ↓reduceIte, interpGrid_shift_add_y hper,
      interpGrid_shift_sub_y hper, interpGrid_apply]
    exact ⟨abs_cd1_1d_le hh ((contDiff_sliceY' hf q.1).of_le one_le_two)
        (fun y ↦ by simpa [partialA, partialY_one] using hM 1 le_rfl one_le_two (q.1, y)) q.2,
      abs_centerDiff2_le_of_deriv2_bound (contDiff_sliceY' hf q.1) hh
        (fun y ↦ hM 2 one_le_two le_rfl (q.1, y)) q.2⟩
private lemma abs_avg4A_sub_le (dir : Bool) {aₗ bₗ L M : ℝ} {N : ℕ} [NeZero N] {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hper : IsBiPeriodic L f) (hM : ∀ q, |partialA dir 2 f q| ≤ M) (p) :
    |avg4A dir (interpGrid aₗ bₗ L N f) p - interpGrid aₗ bₗ L N f p| ≤
      (1 / 4) * M * (meshSize L N) ^ 2 := by
  set q := gridPoint aₗ bₗ L N p; cases dir
  · simp only [avg4A, Bool.false_eq_true, ↓reduceIte, interpGrid_shift_add_x hper,
      interpGrid_shift_sub_x hper, interpGrid_apply]
    exact (abs_centerAvg_sub_le (contDiff_sliceX' hf q.2) (fun x ↦ hM (x, q.2)) q.1 _).trans_eq
      (by ring)
  · simp only [avg4A, ↓reduceIte, interpGrid_shift_add_y hper, interpGrid_shift_sub_y hper,
      interpGrid_apply]
    exact (abs_centerAvg_sub_le (contDiff_sliceY' hf q.1) (fun y ↦ hM (q.1, y)) q.2 _).trans_eq
      (by ring)
private lemma abs_cd12A_sub_le (dir : Bool) {aₗ bₗ L M : ℝ} {N : ℕ} [NeZero N] {f : ℝ × ℝ → ℝ}
    (hL : 0 < L) (hf : ContDiff ℝ 4 f) (hper : IsBiPeriodic L f)
    (hM : ∀ j, 3 ≤ j → j ≤ 4 → ∀ q, |partialA dir j f q| ≤ M) (p) :
    let I := interpGrid aₗ bₗ L N
    |cd1A dir L N (I f) p - I (partialA dir 1 f) p| ≤ (1 / 6) * M * (meshSize L N) ^ 2 ∧
      |cd2A dir L N (I f) p - I (partialA dir 2 f) p| ≤ (1 / 12) * M * (meshSize L N) ^ 2 := by
  have hh := meshSize_pos (N := N) hL; set q := gridPoint aₗ bₗ L N p; cases dir
  · simp only [cd1A, cd2A, partialA, Bool.false_eq_true, ↓reduceIte, interpGrid_shift_add_x hper,
      interpGrid_shift_sub_x hper, interpGrid_apply]
    refine ⟨?_, ?_⟩
    · rw [partialX_one]
      exact (abs_centerDiff1_sub_deriv_le ((contDiff_sliceX' hf q.2).of_le (by norm_num)) hh
        (fun x ↦ hM 3 le_rfl (by omega) (x, q.2)) q.1).trans_eq (by ring)
    · rw [partialX_def]
      exact (abs_centerDiff2_sub_deriv2_le (contDiff_sliceX' hf q.2) hh
        (fun x ↦ hM 4 (by omega) le_rfl (x, q.2)) q.1).trans_eq (by ring)
  · simp only [cd1A, cd2A, partialA, ↓reduceIte, interpGrid_shift_add_y hper,
      interpGrid_shift_sub_y hper, interpGrid_apply]
    refine ⟨?_, ?_⟩
    · rw [partialY_one]
      exact (abs_centerDiff1_sub_deriv_le ((contDiff_sliceY' hf q.1).of_le (by norm_num)) hh
        (fun y ↦ hM 3 le_rfl (by omega) (q.1, y)) q.2).trans_eq (by ring)
    · rw [partialY_def]
      exact (abs_centerDiff2_sub_deriv2_le (contDiff_sliceY' hf q.1) hh
        (fun y ↦ hM 4 (by omega) le_rfl (q.1, y)) q.2).trans_eq (by ring)
private lemma abs_mul_le_of_nonneg {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
private lemma abs_prod_step_bound {a a₀ b b₀ da da₀ db db₀ A B cA cB h2 : ℝ}
    (h1 : |a - a₀| ≤ cA * h2) (h2b : |db| ≤ B) (h3 : |a₀| ≤ A) (h4 : |db - db₀| ≤ cB * h2)
    (h5 : |da - da₀| ≤ cA * h2) (h6 : |b| ≤ B) (h7 : |da₀| ≤ A) (h8 : |b - b₀| ≤ cB * h2) :
    |(a - a₀) * db + a₀ * (db - db₀) + (da - da₀) * b + da₀ * (b - b₀)| ≤
      (2 * (cA * B) + 2 * (cB * A)) * h2 := by
  have t1 := (abs_mul_le_of_nonneg h1 h2b).trans_eq (by ring : cA * h2 * B = (cA * B) * h2)
  have t2 := (abs_mul_le_of_nonneg h3 h4).trans_eq (by ring : A * (cB * h2) = (cB * A) * h2)
  have t3 := (abs_mul_le_of_nonneg h5 h6).trans_eq (by ring : cA * h2 * B = (cA * B) * h2)
  have t4 := (abs_mul_le_of_nonneg h7 h8).trans_eq (by ring : A * (cB * h2) = (cB * A) * h2)
  linarith [abs_add_le ((a - a₀) * db + a₀ * (db - db₀) + (da - da₀) * b) (da₀ * (b - b₀)),
    abs_add_le ((a - a₀) * db + a₀ * (db - db₀)) ((da - da₀) * b),
    abs_add_le ((a - a₀) * db) (a₀ * (db - db₀))]

private lemma abs_diffBwdA_dir_divGrad_sub_le (isY dir : Bool) {aₗ bₗ L Mw Mv : ℝ} {N : ℕ}
    [NeZero N] {w v : ℝ × ℝ → ℝ} (hL : 0 < L) (hw : ContDiff ℝ 5 w) (hv : ContDiff ℝ 5 v)
    (hw_per : IsBiPeriodic L w) (hv_per : IsBiPeriodic L v)
    (hmw : ∀ j ≤ 4, ∀ q, |partialA dir j w q| ≤ Mw ∧
      |partialA dir j (shiftDiffA isY (meshSize L N) w) q| ≤ Mw)
    (hmv : ∀ j, 1 ≤ j → j ≤ 4 → ∀ q, |partialA dir j v q| ≤ Mv ∧
      |partialA dir j (shiftDiffA isY (meshSize L N) v) q| ≤ Mv) (p) :
    let I := interpGrid aₗ bₗ L N
    |diffBwdA isY L N (fun r ↦ avg4A dir (I w) r * cd2A dir L N (I v) r -
          I w r * I (partialA dir 2 v) r) p +
        diffBwdA isY L N (fun r ↦ cd1A dir L N (I v) r * cd1A dir L N (I w) r -
          I (partialA dir 1 v) r * I (partialA dir 1 w) r) p| ≤
      (4 / 3) * Mw * Mv * (meshSize L N) ^ 2 := by
  dsimp only; set I := interpGrid aₗ bₗ L N
  set dw := shiftDiffA isY (meshSize L N) w; set dv := shiftDiffA isY (meshSize L N) v
  have hdw4 : ContDiff ℝ 4 dw := shiftDiffA_contDiff isY (hw.of_le (by norm_num)) _
  have hdv4 : ContDiff ℝ 4 dv := shiftDiffA_contDiff isY (hv.of_le (by norm_num)) _
  have hdw_p := shiftDiffA_per isY hw_per (meshSize L N)
  have hdv_p := shiftDiffA_per isY hv_per (meshSize L N)
  have hw2 : ContDiff ℝ 2 w := hw.of_le (by norm_num)
  have hdw2 : ContDiff ℝ 2 dw := hdw4.of_le (by norm_num)
  have hv2 : ContDiff ℝ 2 v := hv.of_le (by norm_num)
  have hdv2 : ContDiff ℝ 2 dv := hdv4.of_le (by norm_num)
  have hiw : |I w p| ≤ Mw := by
    cases dir <;> simpa [I, interpGrid_apply, partialA] using (hmw 0 (by omega) _).1
  have hidw : |I dw p| ≤ Mw := by
    cases dir <;> simpa [I, interpGrid_apply, partialA] using (hmw 0 (by omega) _).2
  have ha4_w := abs_avg4A_sub_le dir (aₗ := aₗ) (bₗ := bₗ) hw2 hw_per
    (fun q ↦ (hmw 2 (by omega) q).1) p
  have ha4_dw := abs_avg4A_sub_le dir (aₗ := aₗ) (bₗ := bₗ) hdw2 hdw_p
    (fun q ↦ (hmw 2 (by omega) q).2) p
  have hc1_w := abs_cd12A_le dir (aₗ := aₗ) (bₗ := bₗ) hL hw2 hw_per
    (fun j _ _ q ↦ (hmw j (by omega) q).1) (prevA isY p)
  have hc1_dw := abs_cd12A_le dir (aₗ := aₗ) (bₗ := bₗ) hL hdw2 hdw_p
    (fun j _ _ q ↦ (hmw j (by omega) q).2) p
  have hc1e_w := abs_cd12A_sub_le dir (aₗ := aₗ) (bₗ := bₗ) hL (hw.of_le (by norm_num)) hw_per
    (fun j _ h4 q ↦ (hmw j h4 q).1) (prevA isY p)
  have hc1e_dw := abs_cd12A_sub_le dir (aₗ := aₗ) (bₗ := bₗ) hL hdw4 hdw_p
    (fun j _ h4 q ↦ (hmw j h4 q).2) p
  have hc2_v := abs_cd12A_le dir (aₗ := aₗ) (bₗ := bₗ) hL hv2 hv_per
    (fun j h1 _ q ↦ (hmv j h1 (by omega) q).1) (prevA isY p)
  have hc2_dv := abs_cd12A_le dir (aₗ := aₗ) (bₗ := bₗ) hL hdv2 hdv_p
    (fun j h1 _ q ↦ (hmv j h1 (by omega) q).2) p
  have hc12e_vp := abs_cd12A_sub_le dir (aₗ := aₗ) (bₗ := bₗ) hL (hv.of_le (by norm_num)) hv_per
    (fun j _ h4 q ↦ (hmv j (by omega) h4 q).1) p
  have hc12e_v := abs_cd12A_sub_le dir (aₗ := aₗ) (bₗ := bₗ) hL (hv.of_le (by norm_num)) hv_per
    (fun j _ h4 q ↦ (hmv j (by omega) h4 q).1) (prevA isY p)
  have hc12e_dv := abs_cd12A_sub_le dir (aₗ := aₗ) (bₗ := bₗ) hL hdv4 hdv_p
    (fun j _ h4 q ↦ (hmv j (by omega) h4 q).2) p
  have b1 := abs_prod_step_bound ha4_w hc2_dv.2 hiw hc12e_dv.2 ha4_dw hc2_v.2 hidw hc12e_v.2
  have b2 := abs_prod_step_bound hc12e_vp.1 hc1_dw.1 (hmv 1 le_rfl (by omega) _).1 hc1e_dw.1
    hc12e_dv.1 hc1_w.1 (hmv 1 le_rfl (by omega) _).2 hc1e_w.1
  have hstW := diffBwdA_stencils isY dir (L := L) (I w)
  have hstV := diffBwdA_stencils isY dir (L := L) (I v)
  rw [diffBwdA_prod_sub, diffBwdA_prod_sub, diffBwdA_sub, diffBwdA_sub, diffBwdA_sub, diffBwdA_sub,
    hstV.2.2, hstW.1, hstW.2.1, hstV.2.1, diffBwdA_interpGrid isY hw_per,
    diffBwdA_interpGrid isY hv_per, diffBwdA_interpGrid isY (partialA_per dir hv_per 2),
    diffBwdA_interpGrid isY (partialA_per dir hw_per 1),
    diffBwdA_interpGrid isY (partialA_per dir hv_per 1),
    ← partialA_shiftDiffA dir isY (j := 2) hv2, ← partialA_shiftDiffA dir isY (j := 1)
      (hw.of_le (by norm_num)), ← partialA_shiftDiffA dir isY (j := 1) (hv.of_le (by norm_num))]
  exact (abs_add_le _ _).trans ((add_le_add b1 b2).trans_eq (by ring))

private lemma abs_diffBwdA_divAvgGrad_sub_le (isY : Bool) {aₗ bₗ L Mw Mv : ℝ} {N : ℕ} [NeZero N]
    {w v : ℝ × ℝ → ℝ} (hL : 0 < L) (hw : ContDiff ℝ 5 w) (hv : ContDiff ℝ 5 v)
    (hw_per : IsBiPeriodic L w) (hv_per : IsBiPeriodic L v)
    (hMw : ∀ j ≤ 4, ∀ q, |partialX j w q| ≤ Mw ∧ |partialY j w q| ≤ Mw ∧
      |partialX j (shiftDiffA isY (meshSize L N) w) q| ≤ Mw ∧
      |partialY j (shiftDiffA isY (meshSize L N) w) q| ≤ Mw)
    (hMv : ∀ j, 1 ≤ j → j ≤ 4 → ∀ q, |partialX j v q| ≤ Mv ∧ |partialY j v q| ≤ Mv ∧
      |partialX j (shiftDiffA isY (meshSize L N) v) q| ≤ Mv ∧
      |partialY j (shiftDiffA isY (meshSize L N) v) q| ≤ Mv) (p) :
    |diffBwdA isY L N (divAvgGrad L N (interpGrid aₗ bₗ L N w) (interpGrid aₗ bₗ L N v)) p -
        diffBwdA isY L N (interpGrid aₗ bₗ L N (divGrad2D w v)) p| ≤
      (8 / 3) * Mw * Mv * (meshSize L N) ^ 2 := by
  set I := interpGrid aₗ bₗ L N
  have hs_split : divAvgGrad L N (I w) (I v) - I (divGrad2D w v) =
      ((fun r ↦ avg4A false (I w) r * cd2A false L N (I v) r - I w r * I (partialA false 2 v) r) +
        (fun r ↦ cd1A false L N (I v) r * cd1A false L N (I w) r -
          I (partialA false 1 v) r * I (partialA false 1 w) r)) +
      ((fun r ↦ avg4A true (I w) r * cd2A true L N (I v) r - I w r * I (partialA true 2 v) r) +
        (fun r ↦ cd1A true L N (I v) r * cd1A true L N (I w) r -
          I (partialA true 1 v) r * I (partialA true 1 w) r)) := by
    ext r; simp only [Pi.sub_apply, Pi.add_apply]; rw [divAvgGrad_eq_stencils hL]; dsimp only [I]
    rw [interpGrid_apply, divGrad2D_eq_expanded (hw.of_le (by norm_num)) (hv.of_le (by norm_num)),
      laplacian2D_def]; simp only [interpGrid_apply, partialA, Bool.false_eq_true, ↓reduceIte]; ring
  rw [← diffBwdA_sub, hs_split, diffBwdA_add, diffBwdA_add, diffBwdA_add]
  have bx := abs_diffBwdA_dir_divGrad_sub_le isY false (aₗ := aₗ) (bₗ := bₗ) (N := N) hL hw hv
    hw_per hv_per (fun j hj q ↦ ⟨(hMw j hj q).1, (hMw j hj q).2.2.1⟩)
    (fun j h1 h4 q ↦ ⟨(hMv j h1 h4 q).1, (hMv j h1 h4 q).2.2.1⟩) p
  have by_ := abs_diffBwdA_dir_divGrad_sub_le isY true (aₗ := aₗ) (bₗ := bₗ) (N := N) hL hw hv
    hw_per hv_per (fun j hj q ↦ ⟨(hMw j hj q).2.1, (hMw j hj q).2.2.2⟩)
    (fun j h1 h4 q ↦ ⟨(hMv j h1 h4 q).2.1, (hMv j h1 h4 q).2.2.2⟩) p
  exact (abs_add_le _ _).trans ((add_le_add bx by_).trans_eq (by ring))

/-- Pointwise `diffBwdX` truncation error for `divAvgGrad` on `C^5_p` inputs. -/
theorem abs_diffBwdX_divAvgGrad_interpGrid_sub_le {aₗ bₗ L Mw Mv : ℝ} {N : ℕ} [NeZero N]
    {w v : ℝ × ℝ → ℝ} (hL : 0 < L) (hw : ContDiff ℝ 5 w) (hv : ContDiff ℝ 5 v)
    (hw_per : IsBiPeriodic L w) (hv_per : IsBiPeriodic L v)
    (hMw : ∀ j ≤ 4, ∀ q, |partialX j w q| ≤ Mw ∧ |partialY j w q| ≤ Mw ∧
      |partialX j (shiftDiffX (meshSize L N) w) q| ≤ Mw ∧
      |partialY j (shiftDiffX (meshSize L N) w) q| ≤ Mw)
    (hMv : ∀ j, 1 ≤ j → j ≤ 4 → ∀ q, |partialX j v q| ≤ Mv ∧ |partialY j v q| ≤ Mv ∧
      |partialX j (shiftDiffX (meshSize L N) v) q| ≤ Mv ∧
      |partialY j (shiftDiffX (meshSize L N) v) q| ≤ Mv) (p : ZMod N × ZMod N) :
    |diffBwdX L N (divAvgGrad L N (interpGrid aₗ bₗ L N w) (interpGrid aₗ bₗ L N v)) p -
        diffBwdX L N (interpGrid aₗ bₗ L N (divGrad2D w v)) p| ≤
      (8 / 3) * Mw * Mv * (meshSize L N) ^ 2 :=
  abs_diffBwdA_divAvgGrad_sub_le false hL hw hv hw_per hv_per hMw hMv p
/-- Pointwise `diffBwdY` truncation error for `divAvgGrad` on `C^5_p` inputs. -/
theorem abs_diffBwdY_divAvgGrad_interpGrid_sub_le {aₗ bₗ L Mw Mv : ℝ} {N : ℕ} [NeZero N]
    {w v : ℝ × ℝ → ℝ} (hL : 0 < L) (hw : ContDiff ℝ 5 w) (hv : ContDiff ℝ 5 v)
    (hw_per : IsBiPeriodic L w) (hv_per : IsBiPeriodic L v)
    (hMw : ∀ j ≤ 4, ∀ q, |partialX j w q| ≤ Mw ∧ |partialY j w q| ≤ Mw ∧
      |partialX j (shiftDiffY (meshSize L N) w) q| ≤ Mw ∧
      |partialY j (shiftDiffY (meshSize L N) w) q| ≤ Mw)
    (hMv : ∀ j, 1 ≤ j → j ≤ 4 → ∀ q, |partialX j v q| ≤ Mv ∧ |partialY j v q| ≤ Mv ∧
      |partialX j (shiftDiffY (meshSize L N) v) q| ≤ Mv ∧
      |partialY j (shiftDiffY (meshSize L N) v) q| ≤ Mv) (p : ZMod N × ZMod N) :
    |diffBwdY L N (divAvgGrad L N (interpGrid aₗ bₗ L N w) (interpGrid aₗ bₗ L N v)) p -
        diffBwdY L N (interpGrid aₗ bₗ L N (divGrad2D w v)) p| ≤
      (8 / 3) * Mw * Mv * (meshSize L N) ^ 2 :=
  abs_diffBwdA_divAvgGrad_sub_le true hL hw hv hw_per hv_per hMw hMv p

private lemma abs_diffBwdA_dir_divGrad_le (isY dir : Bool) {aₗ bₗ L Mw Mv : ℝ} {N : ℕ}
    [NeZero N] {w v : ℝ × ℝ → ℝ} (hL : 0 < L) (hw : ContDiff ℝ 3 w) (hv : ContDiff ℝ 3 v)
    (hw_per : IsBiPeriodic L w) (hv_per : IsBiPeriodic L v)
    (hmw : ∀ j ≤ 2, ∀ q, |partialA dir j w q| ≤ Mw ∧
      |partialA dir j (shiftDiffA isY (meshSize L N) w) q| ≤ Mw)
    (hmv : ∀ j, 1 ≤ j → j ≤ 2 → ∀ q, |partialA dir j v q| ≤ Mv ∧
      |partialA dir j (shiftDiffA isY (meshSize L N) v) q| ≤ Mv) (p) :
    let I := interpGrid aₗ bₗ L N
    |diffBwdA isY L N (fun r ↦ avg4A dir (I w) r * cd2A dir L N (I v) r) p +
        diffBwdA isY L N (fun r ↦ cd1A dir L N (I v) r * cd1A dir L N (I w) r) p| ≤
      4 * Mw * Mv := by
  dsimp only; set I := interpGrid aₗ bₗ L N
  have hw2 : ContDiff ℝ 2 w := hw.of_le (by norm_num)
  have hv2 : ContDiff ℝ 2 v := hv.of_le (by norm_num)
  have hdw2 : ContDiff ℝ 2 (shiftDiffA isY (meshSize L N) w) := shiftDiffA_contDiff isY hw2 _
  have hdv2 : ContDiff ℝ 2 (shiftDiffA isY (meshSize L N) v) := shiftDiffA_contDiff isY hv2 _
  have hw_a4 := abs_avg4A_le dir (aₗ := aₗ) (bₗ := bₗ) (N := N) hw_per
    (fun q ↦ by cases dir <;> simpa [partialA] using (hmw 0 (by omega) q).1) p
  have hdw_a4 := abs_avg4A_le dir (aₗ := aₗ) (bₗ := bₗ) (N := N) (shiftDiffA_per isY hw_per _)
    (fun q ↦ by cases dir <;> simpa [partialA] using (hmw 0 (by omega) q).2) p
  have hw_c1 := abs_cd12A_le dir (aₗ := aₗ) (bₗ := bₗ) (N := N) hL hw2 hw_per
    (fun j _ h2 q ↦ (hmw j h2 q).1) (prevA isY p)
  have hdw_c1 := abs_cd12A_le dir (aₗ := aₗ) (bₗ := bₗ) (N := N) hL hdw2
    (shiftDiffA_per isY hw_per _) (fun j _ h2 q ↦ (hmw j h2 q).2) p
  have hv_c := abs_cd12A_le dir (aₗ := aₗ) (bₗ := bₗ) (N := N) hL hv2 hv_per
    (fun j h1 h2 q ↦ (hmv j h1 h2 q).1) p
  have hv_c' := abs_cd12A_le dir (aₗ := aₗ) (bₗ := bₗ) (N := N) hL hv2 hv_per
    (fun j h1 h2 q ↦ (hmv j h1 h2 q).1) (prevA isY p)
  have hdv_c := abs_cd12A_le dir (aₗ := aₗ) (bₗ := bₗ) (N := N) hL hdv2
    (shiftDiffA_per isY hv_per _) (fun j h1 h2 q ↦ (hmv j h1 h2 q).2) p
  have hstW := diffBwdA_stencils isY dir (L := L) (I w)
  have hstV := diffBwdA_stencils isY dir (L := L) (I v)
  rw [diffBwdA_prod, diffBwdA_prod, hstW.1, hstW.2.1, hstV.2.1, hstV.2.2,
    diffBwdA_interpGrid isY hw_per, diffBwdA_interpGrid isY hv_per]
  exact (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans ((add_le_add (abs_mul_le_of_nonneg hw_a4 hdv_c.2)
      (abs_mul_le_of_nonneg hdw_a4 hv_c'.2)).trans_eq (by ring : _ = 2 * Mw * Mv)))
    ((abs_add_le _ _).trans ((add_le_add (abs_mul_le_of_nonneg hv_c.1 hdw_c1.1)
      (abs_mul_le_of_nonneg hdv_c.1 hw_c1.1)).trans_eq (by ring : _ = 2 * Mw * Mv)))).trans_eq
    (by ring))

private lemma abs_diffBwdA_divAvgGrad_le (isY : Bool) {aₗ bₗ L Mw Mv : ℝ} {N : ℕ} [NeZero N]
    {w v : ℝ × ℝ → ℝ} (hL : 0 < L) (hw : ContDiff ℝ 3 w) (hv : ContDiff ℝ 3 v)
    (hw_per : IsBiPeriodic L w) (hv_per : IsBiPeriodic L v)
    (hMw : ∀ j ≤ 2, ∀ q, |partialX j w q| ≤ Mw ∧ |partialY j w q| ≤ Mw ∧
      |partialX j (shiftDiffA isY (meshSize L N) w) q| ≤ Mw ∧
      |partialY j (shiftDiffA isY (meshSize L N) w) q| ≤ Mw)
    (hMv : ∀ j, 1 ≤ j → j ≤ 2 → ∀ q, |partialX j v q| ≤ Mv ∧ |partialY j v q| ≤ Mv ∧
      |partialX j (shiftDiffA isY (meshSize L N) v) q| ≤ Mv ∧
      |partialY j (shiftDiffA isY (meshSize L N) v) q| ≤ Mv) (p) :
    |diffBwdA isY L N (divAvgGrad L N (interpGrid aₗ bₗ L N w) (interpGrid aₗ bₗ L N v)) p| ≤
      8 * Mw * Mv := by
  set I := interpGrid aₗ bₗ L N
  have hsp : divAvgGrad L N (I w) (I v) =
      ((fun r ↦ avg4A false (I w) r * cd2A false L N (I v) r) +
        (fun r ↦ cd1A false L N (I v) r * cd1A false L N (I w) r)) +
      ((fun r ↦ avg4A true (I w) r * cd2A true L N (I v) r) +
        (fun r ↦ cd1A true L N (I v) r * cd1A true L N (I w) r)) :=
    funext fun r ↦ by simp only [Pi.add_apply]; rw [divAvgGrad_eq_stencils hL]; ring
  rw [hsp, diffBwdA_add, diffBwdA_add, diffBwdA_add]
  have bx := abs_diffBwdA_dir_divGrad_le isY false (aₗ := aₗ) (bₗ := bₗ) (N := N) hL hw hv
    hw_per hv_per (fun j hj q ↦ ⟨(hMw j hj q).1, (hMw j hj q).2.2.1⟩)
    (fun j h1 h2 q ↦ ⟨(hMv j h1 h2 q).1, (hMv j h1 h2 q).2.2.1⟩) p
  have by_ := abs_diffBwdA_dir_divGrad_le isY true (aₗ := aₗ) (bₗ := bₗ) (N := N) hL hw hv
    hw_per hv_per (fun j hj q ↦ ⟨(hMw j hj q).2.1, (hMw j hj q).2.2.2⟩)
    (fun j h1 h2 q ↦ ⟨(hMv j h1 h2 q).2.1, (hMv j h1 h2 q).2.2.2⟩) p
  exact (abs_add_le _ _).trans ((add_le_add bx by_).trans_eq (by ring))

/-- Uniform pointwise bound `|diffBwdX (divAvgGrad (I_h w) (I_h v)) p| ≤ 8 Mw Mv`. -/
theorem abs_diffBwdX_divAvgGrad_interpGrid_le {aₗ bₗ L Mw Mv : ℝ} {N : ℕ} [NeZero N]
    {w v : ℝ × ℝ → ℝ} (hL : 0 < L) (hw : ContDiff ℝ 3 w) (hv : ContDiff ℝ 3 v)
    (hw_per : IsBiPeriodic L w) (hv_per : IsBiPeriodic L v)
    (hMw : ∀ j ≤ 2, ∀ q, |partialX j w q| ≤ Mw ∧ |partialY j w q| ≤ Mw ∧
      |partialX j (shiftDiffX (meshSize L N) w) q| ≤ Mw ∧
      |partialY j (shiftDiffX (meshSize L N) w) q| ≤ Mw)
    (hMv : ∀ j, 1 ≤ j → j ≤ 2 → ∀ q, |partialX j v q| ≤ Mv ∧ |partialY j v q| ≤ Mv ∧
      |partialX j (shiftDiffX (meshSize L N) v) q| ≤ Mv ∧
      |partialY j (shiftDiffX (meshSize L N) v) q| ≤ Mv) (p : ZMod N × ZMod N) :
    |diffBwdX L N (divAvgGrad L N (interpGrid aₗ bₗ L N w) (interpGrid aₗ bₗ L N v)) p| ≤
      8 * Mw * Mv :=
  abs_diffBwdA_divAvgGrad_le false hL hw hv hw_per hv_per hMw hMv p
/-- Uniform pointwise bound `|diffBwdY (divAvgGrad (I_h w) (I_h v)) p| ≤ 8 Mw Mv`. -/
theorem abs_diffBwdY_divAvgGrad_interpGrid_le {aₗ bₗ L Mw Mv : ℝ} {N : ℕ} [NeZero N]
    {w v : ℝ × ℝ → ℝ} (hL : 0 < L) (hw : ContDiff ℝ 3 w) (hv : ContDiff ℝ 3 v)
    (hw_per : IsBiPeriodic L w) (hv_per : IsBiPeriodic L v)
    (hMw : ∀ j ≤ 2, ∀ q, |partialX j w q| ≤ Mw ∧ |partialY j w q| ≤ Mw ∧
      |partialX j (shiftDiffY (meshSize L N) w) q| ≤ Mw ∧
      |partialY j (shiftDiffY (meshSize L N) w) q| ≤ Mw)
    (hMv : ∀ j, 1 ≤ j → j ≤ 2 → ∀ q, |partialX j v q| ≤ Mv ∧ |partialY j v q| ≤ Mv ∧
      |partialX j (shiftDiffY (meshSize L N) v) q| ≤ Mv ∧
      |partialY j (shiftDiffY (meshSize L N) v) q| ≤ Mv) (p : ZMod N × ZMod N) :
    |diffBwdY L N (divAvgGrad L N (interpGrid aₗ bₗ L N w) (interpGrid aₗ bₗ L N v)) p| ≤
      8 * Mw * Mv :=
  abs_diffBwdA_divAvgGrad_le true hL hw hv hw_per hv_per hMw hMv p

end DiscreteGradOperators

/-! ### 3. Step-0 Discrete $H^1$ Local Truncation Error and Reference Estimates -/

section TruncationH1Main

private lemma partialT_zero_eq' (T : ℝ) (u : ℝ → ℝ × ℝ → ℝ) (t : ℝ) :
    partialT T 0 u t = u t := funext (partialT_zero T u t)
private def SmoothBound5 (T : ℝ) (u : ℝ → ℝ × ℝ → ℝ) (M : ℝ) : Prop :=
  (∀ m ≤ 3, ∀ j ≤ 5, ∀ t ∈ Set.Icc 0 T, ∀ q : ℝ × ℝ,
    |partialX j (partialT T m u t) q| ≤ M ∧ |partialY j (partialT T m u t) q| ≤ M) ∧
  (∀ m ≤ 3, ∀ k ≤ 4, ∀ t ∈ Set.Icc 0 T, ∀ q : ℝ × ℝ,
    |partialX 1 (partialY k (partialT T m u t)) q| ≤ M ∧
      |partialY 1 (partialX k (partialT T m u t)) q| ≤ M)
private lemma exists_fin2_bound {S : Type*} {m₀ k₀ : ℕ} {P : S → Prop} {f g : ℕ → ℕ → S → ℝ}
    (hf : ∀ m ≤ m₀, ∀ k ≤ k₀, ∃ M ≥ 0, ∀ s, P s → |f m k s| ≤ M)
    (hg : ∀ m ≤ m₀, ∀ k ≤ k₀, ∃ M ≥ 0, ∀ s, P s → |g m k s| ≤ M) :
    ∃ M ≥ 0, ∀ m ≤ m₀, ∀ k ≤ k₀, ∀ s, P s → |f m k s| ≤ M ∧ |g m k s| ≤ M := by
  classical
  let b (p : ℕ × ℕ) : ℝ := if hp : p.1 ≤ m₀ ∧ p.2 ≤ k₀ then
    (hf p.1 hp.1 p.2 hp.2).choose + (hg p.1 hp.1 p.2 hp.2).choose else 0
  let I : Finset (ℕ × ℕ) := Finset.range (m₀ + 1) ×ˢ Finset.range (k₀ + 1)
  have hnn : ∀ p ∈ I, 0 ≤ b p := fun p hp ↦ by
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    have hm := Nat.lt_succ_iff.mp (Finset.mem_range.mp h1)
    have hk := Nat.lt_succ_iff.mp (Finset.mem_range.mp h2)
    simp only [b, hm, hk, and_self, dite_true]
    exact add_nonneg (hf p.1 hm p.2 hk).choose_spec.1 (hg p.1 hm p.2 hk).choose_spec.1
  refine ⟨∑ p ∈ I, b p, Finset.sum_nonneg hnn, fun m hm k hk s hs ↦ ?_⟩
  have hle := Finset.single_le_sum (a := (m, k)) hnn
    (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩)
  have h1 := (hf m hm k hk).choose_spec; have h2 := (hg m hm k hk).choose_spec
  simp only [b, hm, hk, and_self, dite_true] at hle
  exact ⟨(h1.2 s hs).trans (by linarith [h2.1]), (h2.2 s hs).trans (by linarith [h1.1])⟩
private lemma exists_smoothBound5 {L T : ℝ} {u : ℝ → ℝ × ℝ → ℝ}
    (hu : IsPeriodicTimeSpaceSmooth L T 3 5 u) (hL : 0 < L) : ∃ M ≥ 0, SmoothBound5 T u M := by
  have hx := exists_fin2_bound (S := ℝ × (ℝ × ℝ)) (m₀ := 3) (k₀ := 5)
    (P := fun s ↦ s.1 ∈ Set.Icc 0 T)
    (fun m hm k hk ↦ let ⟨M, hM, hb⟩ := hu.exists_bound_partialX hL hm hk
      ⟨M, hM, fun s hs ↦ hb s.1 hs s.2⟩)
    (fun m hm k hk ↦ let ⟨M, hM, hb⟩ := hu.exists_bound_partialY hL hm hk
      ⟨M, hM, fun s hs ↦ hb s.1 hs s.2⟩)
  have hy := exists_fin2_bound (S := ℝ × (ℝ × ℝ)) (m₀ := 3) (k₀ := 4)
    (P := fun s ↦ s.1 ∈ Set.Icc 0 T)
    (fun m hm k hk ↦
      let ⟨M, hM, hb⟩ := hu.exists_bound_partialX_one_partialY hL (m := m) (k := k) hm (by omega)
      ⟨M, hM, fun s hs ↦ hb s.1 hs s.2⟩)
    (fun m hm k hk ↦
      let ⟨M, hM, hb⟩ := hu.exists_bound_partialY_one_partialX hL (m := m) (k := k) hm (by omega)
      ⟨M, hM, fun s hs ↦ hb s.1 hs s.2⟩)
  rcases hx with ⟨M₁, hM₁, hb₁⟩; rcases hy with ⟨M₂, hM₂, hb₂⟩
  exact ⟨M₁ + M₂, add_nonneg hM₁ hM₂,
    fun m hm j hj t ht q ↦ ⟨(hb₁ m hm j hj (t, q) ht).1.trans (by linarith),
      (hb₁ m hm j hj (t, q) ht).2.trans (by linarith)⟩,
    fun m hm k hk t ht q ↦ ⟨(hb₂ m hm k hk (t, q) ht).1.trans (by linarith),
      (hb₂ m hm k hk (t, q) ht).2.trans (by linarith)⟩⟩
private lemma SmoothBound5.shiftDiffA_bounds (isY : Bool) {L T h M : ℝ} {u : ℝ → ℝ × ℝ → ℝ}
    (hu : IsPeriodicTimeSpaceSmooth L T 3 5 u) (hb : SmoothBound5 T u M) (hh : 0 < h)
    {m j : ℕ} (hm : m ≤ 3) (hj : j ≤ 4) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (q : ℝ × ℝ) :
    |partialX j (partialT T m u t) q| ≤ M ∧ |partialY j (partialT T m u t) q| ≤ M ∧
    |partialX j (shiftDiffA isY h (partialT T m u t)) q| ≤ M ∧
    |partialY j (shiftDiffA isY h (partialT T m u t)) q| ≤ M := by
  have hcd : ContDiff ℝ (j + 1) (partialT T m u t) :=
    (hu.2.2.1 m hm t ht).of_le (by exact_mod_cast (by omega : j + 1 ≤ 5))
  cases isY
  · exact ⟨(hb.1 m hm j (by omega) t ht q).1, (hb.1 m hm j (by omega) t ht q).2,
      abs_partialX_shiftDiffX_le hh hcd (fun y ↦ (hb.1 m hm (j + 1) (by omega) t ht y).1) q,
      abs_partialY_shiftDiffX_le hh hcd (fun y ↦ (hb.2 m hm j hj t ht y).1) q⟩
  · exact ⟨(hb.1 m hm j (by omega) t ht q).1, (hb.1 m hm j (by omega) t ht q).2,
      abs_partialX_shiftDiffY_le hh hcd (fun y ↦ (hb.2 m hm j hj t ht y).2) q,
      abs_partialY_shiftDiffY_le hh hcd (fun y ↦ (hb.1 m hm (j + 1) (by omega) t ht y).2) q⟩
private lemma abs_list_sum_le' : ∀ l : List ℝ, |l.sum| ≤ (l.map abs).sum
  | [] => by simp
  | a :: t => (abs_add_le a t.sum).trans (add_le_add le_rfl (abs_list_sum_le' t))
private lemma abs_mul_scale' {a b A B s : ℝ} (ha : |a| ≤ A * s) (hb : |b| ≤ B) :
    |a| * |b| ≤ (A * B) * s :=
  (mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)).trans_eq (by ring)
private lemma add_le_mul_add' {a b C x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : a ≤ C) (hb : b ≤ C) :
    a * x + b * y ≤ C * (x + y) := by
  have := mul_le_mul_of_nonneg_right ha hx; have := mul_le_mul_of_nonneg_right hb hy; linarith

private lemma signed_diffBwdA_trunc0_bound (isY : Bool) {aₗ bₗ L T τ σ Mu Mφ Cfac : ℝ}
    {N : ℕ} [NeZero N] {u φ : ℝ → ℝ × ℝ → ℝ} {ε : ℝ → ℝ} (hL : 0 < L) (hT : 0 < T)
    (hτ : 0 < τ) (hτT : τ ≤ T) (hσ : |σ| = 1) (hu : IsPeriodicTimeSpaceSmooth L T 3 5 u)
    (hφ : IsPeriodicTimeSpaceSmooth L T 3 5 φ) (hMu : 0 ≤ Mu) (hMφ : 0 ≤ Mφ) (hCfac : 0 ≤ Cfac)
    (hbu5 : SmoothBound5 T u Mu) (hbφ5 : SmoothBound5 T φ Mφ)
    (hpde : ∀ t ∈ Set.Icc 0 T, ∀ q,
      partialT T 1 u t q = laplacian2D (u t) q + σ * divGrad2D (u t) (φ t) q)
    (hε1 : ∀ t ∈ Set.Icc 0 T, |ε t| ≤ Cfac * (meshSize L N) ^ 2)
    (hε2 : ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      |ε t₂ - ε t₁| ≤ Cfac * |t₂ - t₁| * (meshSize L N) ^ 2) (p : ZMod N × ZMod N) :
    let I := interpGrid aₗ bₗ L N
    |diffBwdA isY L N (τ⁻¹ • ((1 + ε τ) • I (u τ) - (1 + ε 0) • I (u 0)) -
        laplacianH L N ((1 + ε τ) • I (u τ)) -
        σ • divAvgGrad L N ((1 + ε 0) • I (u 0)) (refPhi aₗ bₗ L N φ 0)) p| ≤
      (3 * Mu + 4 * Cfac * Mu + (8 / 3 + 8 * Cfac) * Mu * Mφ) * (τ + (meshSize L N) ^ 2) := by
  dsimp only; set I := interpGrid aₗ bₗ L N; set h := meshSize L N; set x := gridPoint aₗ bₗ L N p
  have hh : 0 < h := meshSize_pos hL
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩; have hτI : τ ∈ Set.Icc 0 T := ⟨hτ.le, hτT⟩
  have hsub : |τ - 0| = τ := by rw [sub_zero, abs_of_pos hτ]
  have hbu := fun {m j : ℕ} (hm : m ≤ 3) (hj : j ≤ 4) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (q : ℝ × ℝ) ↦
    hbu5.shiftDiffA_bounds isY hu hh hm hj ht q
  have hφb : ∀ j, 1 ≤ j → j ≤ 4 → ∀ q, |partialX j (φ 0) q| ≤ Mφ ∧ |partialY j (φ 0) q| ≤ Mφ ∧
      |partialX j (shiftDiffA isY h (φ 0)) q| ≤ Mφ ∧ |partialY j (shiftDiffA isY h (φ 0)) q| ≤ Mφ :=
    fun j _ hj q ↦ by simpa [partialT_zero_eq'] using
      hbφ5.shiftDiffA_bounds isY hφ hh (m := 0) (by omega) hj h0 q
  have hit_t : ∀ (f : ℝ → ℝ × ℝ → ℝ) (m : ℕ),
      (∀ q, ContDiffOn ℝ m (fun s ↦ f s q) (Set.Icc 0 T)) → ∀ t ∈ Set.Icc 0 T, ∀ q,
      iteratedDerivWithin m (fun s ↦ shiftDiffA isY h (f s) q) (Set.Icc 0 T) t =
        shiftDiffA isY h (partialT T m f t) q := fun f m hf t ht q ↦ by
    cases isY; · exact partialT_shiftDiffX hT hf ht q
    · exact partialT_shiftDiffY hT hf ht q
  have hcd_t : ∀ (f : ℝ → ℝ × ℝ → ℝ) (m : ℕ),
      (∀ q, ContDiffOn ℝ m (fun s ↦ f s q) (Set.Icc 0 T)) →
      ∀ q, ContDiffOn ℝ m (fun s ↦ shiftDiffA isY h (f s) q) (Set.Icc 0 T) := fun f m hf q ↦ by
    cases isY; · exact contDiffOn_const.mul ((hf q).sub (hf (q.1 - h, q.2)))
    · exact contDiffOn_const.mul ((hf q).sub (hf (q.1, q.2 - h)))
  have hu_cd2 : ∀ q, ContDiffOn ℝ 2 (fun s ↦ u s q) (Set.Icc 0 T) :=
    fun q ↦ (hu.contDiffOn_eval q).of_le (by norm_num)
  have hdu_cd2 : ContDiffOn ℝ 2 (fun s ↦ shiftDiffA isY h (u s) x) (Set.Icc 0 T) :=
    hcd_t u 2 hu_cd2 x
  have hdt : |(shiftDiffA isY h (u τ) x - shiftDiffA isY h (u 0) x) / τ -
      shiftDiffA isY h (partialT T 1 u 0) x| ≤ Mu * τ / 2 := by
    have h1 := abs_fwdDiff_sub_derivWithin_le hdu_cd2 hτ hτT fun s hs ↦ by
      rw [hit_t u 2 hu_cd2 s hs x]
      simpa [partialX_zero] using (hbu (m := 2) (by omega) (j := 0) (by omega) hs x).2.2.1
    have h2 := hit_t u 1 (fun q ↦ (hu_cd2 q).of_le one_le_two) 0 h0 x
    rw [iteratedDerivWithin_one] at h2; rwa [h2] at h1
  have hdt_bd : |(shiftDiffA isY h (u τ) x - shiftDiffA isY h (u 0) x) / τ| ≤ Mu := by
    rw [abs_div, abs_of_pos hτ, div_le_iff₀ hτ]
    have h1 := abs_sub_le_mul_of_derivWithin_bound (hdu_cd2.of_le one_le_two) h0 hτI fun s hs ↦ by
      rw [← iteratedDerivWithin_one, hit_t u 1 (fun q ↦ (hu_cd2 q).of_le one_le_two) s hs x]
      simpa [partialX_zero] using (hbu (m := 1) (by omega) (j := 0) (by omega) hs x).2.2.1
    rwa [hsub] at h1
  have hlap_t : |shiftDiffA isY h (laplacian2D (u τ)) x -
      shiftDiffA isY h (laplacian2D (u 0)) x| ≤ 2 * Mu * τ := by
    have huτ2 := (hu.contDiff_eval hτI).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 5)
    have hu02 := (hu.contDiff_eval h0).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 5)
    have hpx_comm : ∀ {f : ℝ × ℝ → ℝ}, ContDiff ℝ 2 f →
        partialX 2 (shiftDiffA isY h f) = shiftDiffA isY h (partialX 2 f) := fun hf ↦
      partialA_shiftDiffA false isY hf h
    have hpy_comm : ∀ {f : ℝ × ℝ → ℝ}, ContDiff ℝ 2 f →
        partialY 2 (shiftDiffA isY h f) = shiftDiffA isY h (partialY 2 f) := fun hf ↦
      partialA_shiftDiffA true isY hf h
    rw [← laplacian2D_shiftDiffA isY huτ2, ← laplacian2D_shiftDiffA isY hu02, laplacian2D_def,
      laplacian2D_def, show ∀ a b c d : ℝ, a + b - (c + d) = (a - c) + (b - d) by intros; ring,
      hpx_comm huτ2, hpx_comm hu02, hpy_comm huτ2, hpy_comm hu02]
    have hpx2 : ∀ q, ContDiffOn ℝ 1 (fun s ↦ partialX 2 (u s) q) (Set.Icc 0 T) := fun q ↦
      (hu.contDiffOn_partialX (a := 2) (by omega) q).of_le (by norm_num)
    have hpy2 : ∀ q, ContDiffOn ℝ 1 (fun s ↦ partialY 2 (u s) q) (Set.Icc 0 T) := fun q ↦
      (hu.contDiffOn_partialY (b := 2) (by omega) q).of_le (by norm_num)
    have hx := abs_sub_le_mul_of_derivWithin_bound (hcd_t _ 1 hpx2 x) h0 hτI fun s hs ↦ by
      rw [← iteratedDerivWithin_one, hit_t _ 1 hpx2 s hs x,
        show partialT T 1 (fun s ↦ partialX 2 (u s)) s = partialX 2 (partialT T 1 u s) from funext
          fun q ↦ hu.iteratedDerivWithin_partialX_eq hT (by omega) (by omega) hs q,
        ← hpx_comm ((hu.2.2.1 1 (by omega) s hs).of_le (by norm_num))]
      exact (hbu (m := 1) (by omega) (j := 2) (by omega) hs x).2.2.1
    have hy := abs_sub_le_mul_of_derivWithin_bound (hcd_t _ 1 hpy2 x) h0 hτI fun s hs ↦ by
      rw [← iteratedDerivWithin_one, hit_t _ 1 hpy2 s hs x,
        show partialT T 1 (fun s ↦ partialY 2 (u s)) s = partialY 2 (partialT T 1 u s) from funext
          fun q ↦ hu.iteratedDerivWithin_partialY_eq hT (by omega) (by omega) hs q,
        ← hpy_comm ((hu.2.2.1 1 (by omega) s hs).of_le (by norm_num))]
      exact (hbu (m := 1) (by omega) (j := 2) (by omega) hs x).2.2.2
    rw [hsub] at hx hy; exact (abs_add_le _ _).trans (by linarith)
  have hlap_bd : |diffBwdA isY L N (laplacianH L N (I (u τ))) p| ≤ 2 * Mu := by
    have hdu_cd : ContDiff ℝ 2 (shiftDiffA isY h (u τ)) :=
      shiftDiffA_contDiff isY ((hu.contDiff_eval hτI).of_le (by norm_num)) h
    have hdu_per := shiftDiffA_per isY (hu.1 τ hτI) h
    rw [diffBwdA_laplacianH, diffBwdA_interpGrid isY (hu.1 τ hτI), laplacianH_apply,
      interpGrid_shift_add_x hdu_per, interpGrid_shift_sub_x hdu_per,
      interpGrid_shift_add_y hdu_per, interpGrid_shift_sub_y hdu_per, interpGrid_apply]
    have hbd2 := fun z ↦ (hbu (m := 0) (by omega) (j := 2) (by omega) hτI z).2.2
    simp only [partialT_zero_eq'] at hbd2; set g := shiftDiffA isY h (u τ)
    rw [show (h ^ 2)⁻¹ * (g (x.1 + h, x.2) + g (x.1 - h, x.2) +
          g (x.1, x.2 + h) + g (x.1, x.2 - h) - 4 * g x) =
        (g (x.1 + h, x.2) - 2 * g x + g (x.1 - h, x.2)) / h ^ 2 +
        (g (x.1, x.2 + h) - 2 * g x + g (x.1, x.2 - h)) / h ^ 2 by field_simp [hh.ne']; ring]
    exact (abs_add_le _ _).trans ((add_le_add
      (abs_centerDiff2_le_of_deriv2_bound (contDiff_sliceX' hdu_cd x.2) hh
        (fun z ↦ (hbd2 (z, x.2)).1) x.1)
      (abs_centerDiff2_le_of_deriv2_bound (contDiff_sliceY' hdu_cd x.1) hh
        (fun z ↦ (hbd2 (x.1, z)).2) x.2)).trans_eq (by ring))
  have hlap_err : |diffBwdA isY L N (laplacianH L N (I (u τ))) p -
      diffBwdA isY L N (I (laplacian2D (u τ))) p| ≤ (Mu / 6) * h ^ 2 := by
    cases isY
    · exact (abs_diffBwdX_laplacianH_interpGrid_sub_le (aₗ := aₗ) (bₗ := bₗ) (N := N) hL
        (hu.contDiff_eval hτI) (hu.1 τ hτI)
        (fun y ↦ by simpa [partialT_zero_eq'] using (hbu5.1 0 (by omega) 5 le_rfl τ hτI y).1)
        (fun y ↦ by simpa [partialT_zero_eq'] using (hbu5.2 0 (by omega) 4 le_rfl τ hτI y).1)
        p).trans_eq (by ring)
    · exact (abs_diffBwdY_laplacianH_interpGrid_sub_le (aₗ := aₗ) (bₗ := bₗ) (N := N) hL
        (hu.contDiff_eval hτI) (hu.1 τ hτI)
        (fun y ↦ by simpa [partialT_zero_eq'] using (hbu5.2 0 (by omega) 4 le_rfl τ hτI y).2)
        (fun y ↦ by simpa [partialT_zero_eq'] using (hbu5.1 0 (by omega) 5 le_rfl τ hτI y).2)
        p).trans_eq (by ring)
  have hdiv_err := abs_diffBwdA_divAvgGrad_sub_le isY (aₗ := aₗ) (bₗ := bₗ) (N := N) hL
    (hu.contDiff_eval h0) (hφ.contDiff_eval h0) (hu.1 0 h0) (hφ.1 0 h0)
    (fun j hj y ↦ by simpa [partialT_zero_eq'] using hbu (m := 0) (by omega) hj h0 y) hφb p
  have hdiv_bd := abs_diffBwdA_divAvgGrad_le isY (aₗ := aₗ) (bₗ := bₗ) (N := N) hL
    ((hu.contDiff_eval h0).of_le (by norm_num)) ((hφ.contDiff_eval h0).of_le (by norm_num))
    (hu.1 0 h0) (hφ.1 0 h0)
    (fun j hj y ↦ by simpa [partialT_zero_eq'] using hbu (m := 0) (by omega) (by omega) h0 y)
    (fun j h1 hj y ↦ hφb j h1 (by omega) y) p
  rw [laplacianH_smul, divAvgGrad_refPhi, divAvgGrad_smul_left]
  simp only [diffBwdA_sub, diffBwdA_smul]
  have hpde0 : shiftDiffA isY h (partialT T 1 u 0) x =
      shiftDiffA isY h (laplacian2D (u 0)) x + σ * shiftDiffA isY h (divGrad2D (u 0) (φ 0)) x := by
    have hfun := funext (hpde 0 h0)
    cases isY <;> simp only [shiftDiffA, Bool.false_eq_true, ↓reduceIte, shiftDiffX_def,
      shiftDiffY_def, hfun] <;> ring
  rw [diffBwdA_interpGrid isY (isBiPeriodic_laplacian2D (hu.1 τ hτI)), interpGrid_apply] at hlap_err
  rw [diffBwdA_interpGrid isY (isBiPeriodic_divGrad2D (hu.1 0 h0) (hφ.1 0 h0)),
    interpGrid_apply] at hdiv_err
  rw [diffBwdA_interpGrid isY (hu.1 τ hτI), diffBwdA_interpGrid isY (hu.1 0 h0)]
  change |τ⁻¹ * ((1 + ε τ) * shiftDiffA isY h (u τ) x - (1 + ε 0) * shiftDiffA isY h (u 0) x) -
      (1 + ε τ) * _ - σ * ((1 + ε 0) * _)| ≤ _
  set Lp := diffBwdA isY L N (laplacianH L N (I (u τ))) p
  set Dg := diffBwdA isY L N (divAvgGrad L N (I (u 0)) (I (φ 0))) p
  rw [show τ⁻¹ * ((1 + ε τ) * shiftDiffA isY h (u τ) x - (1 + ε 0) * shiftDiffA isY h (u 0) x) -
      (1 + ε τ) * Lp - σ * ((1 + ε 0) * Dg) =
      [(shiftDiffA isY h (u τ) x - shiftDiffA isY h (u 0) x) / τ -
          shiftDiffA isY h (partialT T 1 u 0) x, -(Lp - shiftDiffA isY h (laplacian2D (u τ)) x),
        -(shiftDiffA isY h (laplacian2D (u τ)) x - shiftDiffA isY h (laplacian2D (u 0)) x),
        -(σ * (Dg - shiftDiffA isY h (divGrad2D (u 0) (φ 0)) x)),
        ((ε τ - ε 0) / τ) * shiftDiffA isY h (u τ) x,
        ε 0 * ((shiftDiffA isY h (u τ) x - shiftDiffA isY h (u 0) x) / τ),
        -(ε τ * Lp), -(σ * (ε 0 * Dg))].sum by
    simp only [List.sum_cons, List.sum_nil]; rw [hpde0]; field_simp [hτ.ne']; ring]
  refine (abs_list_sum_le' _).trans ?_
  simp only [List.map, List.sum_cons, List.sum_nil, abs_neg, add_zero, abs_mul, hσ, one_mul]
  have huτ_bd : |shiftDiffA isY h (u τ) x| ≤ Mu := by
    simpa [partialT_zero_eq', partialX_zero] using
      (hbu (m := 0) (by omega) (j := 0) (by omega) hτI x).2.2.1
  have heps_d : |(ε τ - ε 0) / τ| ≤ Cfac * h ^ 2 := by
    rw [abs_div, abs_of_pos hτ, div_le_iff₀ hτ]
    have h2 := hε2 0 h0 τ hτI; rw [hsub] at h2; exact h2.trans_eq (by ring)
  have b1 := abs_mul_scale' heps_d huτ_bd; have b2 := abs_mul_scale' (hε1 0 h0) hdt_bd
  have b3 := (abs_mul_scale' (hε1 τ hτI) hlap_bd).trans_eq (by ring : _ = 2 * Cfac * Mu * h ^ 2)
  have b4 := (abs_mul_scale' (hε1 0 h0) hdiv_bd).trans_eq (by ring : _ = 8 * Cfac * Mu * Mφ * h ^ 2)
  change |Lp - shiftDiffA isY h (laplacian2D (u τ)) x| ≤ _ at hlap_err
  change |Dg - shiftDiffA isY h (divGrad2D (u 0) (φ 0)) x| ≤ (8 / 3) * Mu * Mφ * h ^ 2 at hdiv_err
  have hnn : 0 ≤ Cfac * Mu ∧ 0 ≤ Mu * Mφ ∧ 0 ≤ Cfac * Mu * Mφ :=
    ⟨by positivity, by positivity, by positivity⟩
  exact (by linarith : _ ≤ ((5 / 2) * Mu) * τ +
      (Mu / 6 + 4 * Cfac * Mu + (8 / 3 + 8 * Cfac) * Mu * Mφ) * h ^ 2).trans
    (add_le_mul_add' hτ.le (sq_nonneg h) (by linarith) (by linarith))
private lemma h1Norm_le_l2_add_diffBwd {L : ℝ} {N : ℕ} [NeZero N] (u : GridFun N) :
    h1Norm L N u ≤ l2Norm L N u + l2Norm L N (diffBwdX L N u) + l2Norm L N (diffBwdY L N u) := by
  have hsq : h1Norm L N u ^ 2 ≤
      (l2Norm L N u + l2Norm L N (diffBwdX L N u) + l2Norm L N (diffBwdY L N u)) ^ 2 := by
    rw [h1Norm_sq, h1Inner_def, gradL2Inner_def, ← l2Norm_sq, ← l2Norm_sq, ← l2Norm_sq]
    nlinarith [l2Norm_nonneg L N u, l2Norm_nonneg L N (diffBwdX L N u),
      l2Norm_nonneg L N (diffBwdY L N u)]
  nlinarith [h1Norm_nonneg L N u, l2Norm_nonneg L N u,
    l2Norm_nonneg L N (diffBwdX L N u), l2Norm_nonneg L N (diffBwdY L N u)]

/-- **Step-0 $H^1$ Local Truncation Error Estimate** (Section 4, Theorem 4.4 of Tong–Cai):
under exact solution regularity $C^3([0, T]; C^5_p(\Omega))$, the first-step local truncation
errors satisfy $\|R_p^0\|_{H^1} + \|R_n^0\|_{H^1} \le C(\tau + h^2)$. -/
theorem lemma_local_truncation_h1_step0 {aₗ bₗ L T : ℝ} {p n φ : ℝ → ℝ × ℝ → ℝ}
    (hL : 0 < L) (hT : 0 < T) (hsol : IsPeriodicPNPSolution aₗ bₗ L T p n φ)
    (hp : IsPeriodicTimeSpaceSmooth L T 3 5 p) (hn : IsPeriodicTimeSpaceSmooth L T 3 5 n)
    (hφ : IsPeriodicTimeSpaceSmooth L T 3 5 φ) :
    ∃ h₁ > 0, ∃ C > 0, ∀ (N : ℕ) [NeZero N], meshSize L N < h₁ → ∀ τ : ℝ, 0 < τ → τ ≤ T →
      h1Norm L N (truncP0 aₗ bₗ L N τ p n φ) + h1Norm L N (truncN0 aₗ bₗ L N τ p n φ) ≤
        C * (τ + (meshSize L N) ^ 2) := by
  obtain ⟨h₁a, hh₁a, C₀, hC₀, hloc0⟩ := lemma_local_truncation (aₗ := aₗ) (bₗ := bₗ)
    hL hT hsol (hp.mono le_rfl (by omega)) (hn.mono le_rfl (by omega)) (hφ.mono le_rfl (by omega))
  obtain ⟨h₁b, hh₁b, Cfac, hCfac, hfac⟩ := exists_factor_bounds (aₗ := aₗ) (bₗ := bₗ)
    hL hT hsol (hp.mono (by omega) (by omega)) (hn.mono (by omega) (by omega))
    (hφ.mono (by omega) (by omega))
  obtain ⟨Mp, hMp, hbp⟩ := exists_smoothBound5 hp hL
  obtain ⟨Mn, hMn, hbn⟩ := exists_smoothBound5 hn hL
  obtain ⟨Mφ, hMφ, hbφ⟩ := exists_smoothBound5 hφ hL
  set M := Mp + Mn; set K₁ := 3 * M + 4 * Cfac * M + (8 / 3 + 8 * Cfac) * M * Mφ
  have hK₁ : 0 ≤ K₁ := by positivity
  set C := C₀ + 4 * L * K₁ + 1
  refine ⟨min h₁a h₁b, lt_min hh₁a hh₁b, C, by positivity, fun N _ hhlt τ hτ hτT ↦ ?_⟩
  have hfacN := hfac N (lt_of_lt_of_le hhlt (min_le_right _ _))
  have hε1 := fun t (ht : t ∈ Set.Icc 0 T) ↦ (hfacN.2.1 t ht).2.2.2.2
  have hε2 := fun t₁ (ht₁ : t₁ ∈ Set.Icc 0 T) t₂ (ht₂ : t₂ ∈ Set.Icc 0 T) ↦
    hfacN.2.2 t₁ ht₁ t₂ ht₂
  have hK_le : ∀ u₀, 0 ≤ u₀ → u₀ ≤ M → 3 * u₀ + 4 * Cfac * u₀ + (8 / 3 + 8 * Cfac) * u₀ * Mφ ≤ K₁ :=
    fun u₀ hu₀ hle ↦ by
      dsimp only [K₁]; have hd := sub_nonneg.mpr hle
      nlinarith [mul_nonneg hCfac.le hd, mul_nonneg hd hMφ,
        mul_nonneg hCfac.le (mul_nonneg hd hMφ)]
  have hl2_sup : ∀ (f : GridFun N), (∀ q, |f q| ≤ K₁ * (τ + (meshSize L N) ^ 2)) →
      l2Norm L N f ≤ L * K₁ * (τ + (meshSize L N) ^ 2) := fun f hf ↦
    (l2Norm_le_mul_lInfNorm hL.le f).trans
      ((mul_le_mul_of_nonneg_left (Finset.sup'_le _ _ fun q _ ↦ hf q) hL.le).trans_eq (by ring))
  have hP_l2 : ∀ isY : Bool, l2Norm L N (diffBwdA isY L N (truncP0 aₗ bₗ L N τ p n φ)) ≤
      L * K₁ * (τ + (meshSize L N) ^ 2) := fun isY ↦ hl2_sup _ fun q ↦ by
    rw [truncP0_def, ← one_smul ℝ (divAvgGrad L N _ _)]
    simp only [refP_def]
    exact (signed_diffBwdA_trunc0_bound isY hL hT hτ hτT abs_one hp hφ hMp hMφ hCfac.le hbp hbφ
      (fun t ht q ↦ by linarith [(hsol.2.2.2 t ht q).1])
      (fun t ht ↦ by
        linarith [hε1 t ht, abs_nonneg (epsN aₗ bₗ L N p n t),
          abs_nonneg (epsPhi aₗ bₗ L N φ t)])
      (fun t₁ h1 t₂ h2 ↦ by
        linarith [hε2 t₁ h1 t₂ h2,
          abs_nonneg (epsN aₗ bₗ L N p n t₂ - epsN aₗ bₗ L N p n t₁)]) q).trans
      (mul_le_mul_of_nonneg_right (hK_le Mp hMp (by linarith)) (by positivity))
  have hN_l2 : ∀ isY : Bool, l2Norm L N (diffBwdA isY L N (truncN0 aₗ bₗ L N τ p n φ)) ≤
      L * K₁ * (τ + (meshSize L N) ^ 2) := fun isY ↦ hl2_sup _ fun q ↦ by
    rw [truncN0_def, ← sub_neg_eq_add, ← neg_one_smul ℝ (divAvgGrad L N _ _)]
    simp only [refN_def]
    exact (signed_diffBwdA_trunc0_bound isY hL hT hτ hτT (by norm_num) hn hφ hMn hMφ hCfac.le
      hbn hbφ (fun t ht q ↦ by linarith [(hsol.2.2.2 t ht q).2.1])
      (fun t ht ↦ by
        linarith [hε1 t ht, abs_nonneg (epsP aₗ bₗ L N p n t),
          abs_nonneg (epsPhi aₗ bₗ L N φ t)])
      (fun t₁ h1 t₂ h2 ↦ by
        linarith [hε2 t₁ h1 t₂ h2,
          abs_nonneg (epsP aₗ bₗ L N p n t₂ - epsP aₗ bₗ L N p n t₁)]) q).trans
      (mul_le_mul_of_nonneg_right (hK_le Mn hMn (by linarith)) (by positivity))
  have hl2_0 := (hloc0 N (lt_of_lt_of_le hhlt (min_le_left _ _)) τ hτ).2.1 hτT
  have hP_h1 := h1Norm_le_l2_add_diffBwd (L := L) (truncP0 aₗ bₗ L N τ p n φ)
  have hN_h1 := h1Norm_le_l2_add_diffBwd (L := L) (truncN0 aₗ bₗ L N τ p n φ)
  have hs_nn : 0 ≤ τ + (meshSize L N) ^ 2 := by positivity
  have hC_eq : C * (τ + (meshSize L N) ^ 2) = C₀ * (τ + (meshSize L N) ^ 2) +
      4 * (L * K₁ * (τ + (meshSize L N) ^ 2)) + 1 * (τ + (meshSize L N) ^ 2) := by
    dsimp only [C]; ring
  have hPx : l2Norm L N (diffBwdX L N (truncP0 aₗ bₗ L N τ p n φ)) ≤
      L * K₁ * (τ + (meshSize L N) ^ 2) := hP_l2 false
  have hPy : l2Norm L N (diffBwdY L N (truncP0 aₗ bₗ L N τ p n φ)) ≤
      L * K₁ * (τ + (meshSize L N) ^ 2) := hP_l2 true
  have hNx : l2Norm L N (diffBwdX L N (truncN0 aₗ bₗ L N τ p n φ)) ≤
      L * K₁ * (τ + (meshSize L N) ^ 2) := hN_l2 false
  have hNy : l2Norm L N (diffBwdY L N (truncN0 aₗ bₗ L N τ p n φ)) ≤
      L * K₁ * (τ + (meshSize L N) ^ 2) := hN_l2 true
  linarith
private lemma exists_h1Norm_interpGrid_bound {aₗ bₗ L T : ℝ} {u : ℝ → ℝ × ℝ → ℝ}
    (hL : 0 < L) (hu : IsPeriodicTimeSpaceSmooth L T 1 2 u) : ∃ M ≥ 0, ∀ (N : ℕ) [NeZero N],
    ∀ t ∈ Set.Icc 0 T, h1Norm L N (interpGrid aₗ bₗ L N (u t)) ≤ M := by
  obtain ⟨M0, hM0, hb0⟩ := hu.exists_bound_partialX hL (m := 0) (k := 0) (by omega) (by omega)
  obtain ⟨Mx, hMx, hbx⟩ := hu.exists_bound_partialX hL (m := 0) (k := 1) (by omega) (by omega)
  obtain ⟨My, hMy, hby⟩ := hu.exists_bound_partialY hL (m := 0) (k := 1) (by omega) (by omega)
  refine ⟨L * (M0 + Mx + My), by positivity, fun N _ t ht ↦ ?_⟩
  have hh : 0 < meshSize L N := meshSize_pos hL
  have h0 : l2Norm L N (interpGrid aₗ bₗ L N (u t)) ≤ L * M0 :=
    (l2Norm_le_mul_lInfNorm hL.le _).trans (mul_le_mul_of_nonneg_left (Finset.sup'_le _ _ fun q _ ↦
      by simpa [interpGrid_apply, partialX_zero, partialT_zero_eq'] using hb0 t ht _) hL.le)
  have hx : l2Norm L N (diffBwdX L N (interpGrid aₗ bₗ L N (u t))) ≤ L * Mx := by
    rw [diffBwdX_interpGrid_eq (hu.1 t ht)]
    exact (l2Norm_le_mul_lInfNorm hL.le _).trans (mul_le_mul_of_nonneg_left
      (Finset.sup'_le _ _ fun q _ ↦ abs_shiftDiffX_le_of_partialX_one hh
        ((hu.contDiff_eval ht).of_le one_le_two)
        (fun y ↦ by simpa [partialT_zero_eq'] using hbx t ht y) _) hL.le)
  have hy : l2Norm L N (diffBwdY L N (interpGrid aₗ bₗ L N (u t))) ≤ L * My := by
    rw [diffBwdY_interpGrid_eq (hu.1 t ht)]
    exact (l2Norm_le_mul_lInfNorm hL.le _).trans (mul_le_mul_of_nonneg_left
      (Finset.sup'_le _ _ fun q _ ↦ abs_shiftDiffY_le_of_partialY_one hh
        ((hu.contDiff_eval ht).of_le one_le_two)
        (fun y ↦ by simpa [partialT_zero_eq'] using hby t ht y) _) hL.le)
  linarith [h1Norm_le_l2_add_diffBwd (L := L) (interpGrid aₗ bₗ L N (u t))]

/-- Discrete $H^1$ comparison between biased reference densities `(refP, refN)` and nodal
interpolants `(I_h p, I_h n)`:
$\|p_h(t) - I_h p(t)\|_{H^1} + \|n_h(t) - I_h n(t)\|_{H^1} \le C h^2$. -/
theorem exists_ref_sub_interp_h1_bounds {aₗ bₗ L T : ℝ} {p n φ : ℝ → ℝ × ℝ → ℝ}
    (hL : 0 < L) (hT : 0 < T) (hsol : IsPeriodicPNPSolution aₗ bₗ L T p n φ)
    (hp : IsPeriodicTimeSpaceSmooth L T 1 2 p) (hn : IsPeriodicTimeSpaceSmooth L T 1 2 n)
    (hφ : IsPeriodicTimeSpaceSmooth L T 1 2 φ) :
    ∃ h₁ > 0, ∃ C > 0, ∀ (N : ℕ) [NeZero N], meshSize L N < h₁ → ∀ t ∈ Set.Icc 0 T,
      h1Norm L N (refP aₗ bₗ L N p n t - interpGrid aₗ bₗ L N (p t)) +
        h1Norm L N (refN aₗ bₗ L N p n t - interpGrid aₗ bₗ L N (n t)) ≤
          C * (meshSize L N) ^ 2 := by
  obtain ⟨h₁, hh₁, Cfac, hCfac, hfac⟩ := exists_factor_bounds hL hT hsol hp hn hφ
  obtain ⟨Mp, hMp, hbp⟩ := exists_h1Norm_interpGrid_bound (aₗ := aₗ) (bₗ := bₗ) hL hp
  obtain ⟨Mn, hMn, hbn⟩ := exists_h1Norm_interpGrid_bound (aₗ := aₗ) (bₗ := bₗ) hL hn
  refine ⟨h₁, hh₁, (Mp + Mn) * Cfac + 1, by positivity, fun N _ hhlt t ht ↦ ?_⟩
  have hP_smul : refP aₗ bₗ L N p n t - interpGrid aₗ bₗ L N (p t) =
      epsP aₗ bₗ L N p n t • interpGrid aₗ bₗ L N (p t) := by
    ext q; simp only [refP_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hN_smul : refN aₗ bₗ L N p n t - interpGrid aₗ bₗ L N (n t) =
      epsN aₗ bₗ L N p n t • interpGrid aₗ bₗ L N (n t) := by
    ext q; simp only [refN_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have heps := ((hfac N hhlt).2.1 t ht).2.2.2.2
  rw [hP_smul, hN_smul, h1Norm_smul, h1Norm_smul]
  have h1 := mul_le_mul_of_nonneg_left ((hbp N t ht).trans (by linarith : Mp ≤ Mp + Mn))
    (abs_nonneg (epsP aₗ bₗ L N p n t))
  have h2 := mul_le_mul_of_nonneg_left ((hbn N t ht).trans (by linarith : Mn ≤ Mp + Mn))
    (abs_nonneg (epsN aₗ bₗ L N p n t))
  have hmul := mul_le_mul_of_nonneg_right
    (by linarith [abs_nonneg (epsPhi aₗ bₗ L N φ t)] :
      |epsP aₗ bₗ L N p n t| + |epsN aₗ bₗ L N p n t| ≤ Cfac * (meshSize L N) ^ 2)
    (add_nonneg hMp hMn)
  linarith [sq_nonneg (meshSize L N)]

/-- The discrete vector $H^1$ norm $\|\nabla_h^- (\phi_h(t) - \psi)\|_{H^1}$ is invariant under
replacing `refPhi` by `interpGrid`, since they differ by a spatially constant grid function. -/
theorem gradH1Norm_refPhi_sub_eq (aₗ bₗ L : ℝ) (N : ℕ) [NeZero N]
    (φ : ℝ → ℝ × ℝ → ℝ) (t : ℝ) (ψ : GridFun N) :
    gradH1Norm L N (refPhi aₗ bₗ L N φ t - ψ) =
      gradH1Norm L N (interpGrid aₗ bₗ L N (φ t) - ψ) := by
  simp only [gradH1Norm_def, gradL2Inner_def, diffBwdX_sub, diffBwdY_sub, diffBwdX_refPhi,
    diffBwdY_refPhi]

end TruncationH1Main

end Papers.arxiv_2403_04291
