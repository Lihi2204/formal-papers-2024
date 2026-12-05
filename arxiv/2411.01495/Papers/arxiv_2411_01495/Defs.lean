module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Bielawski, Thiparat Chotibut,
   Fryderyk Falniowski, Michał Misiurewicz, Georgios Piliouras, "Interval maps mimicking circle
   rotations", arXiv:2411.01495, https://arxiv.org/abs/2411.01495. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Interval.BasinDensity
public import Mathlib.Topology.Instances.AddCircle.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Definitions, Standing Assumptions, and Basic Properties

This module formalizes Section 2 (`sec-naa`) of Bielawski, Chotibut, Falniowski, Misiurewicz, and
Piliouras, *Interval maps mimicking circle rotations* (`arXiv:2411.01495`), defining the family
$\mathfrak{F}$ of smooth interval maps $F(x) = x + b - g(x)$ ($b = k/n$ with $0 < k < n$ coprime)
having negative Schwarzian derivative and satisfying hypotheses (A), (B), and (C), together with
the piecewise-linear comparison rotation $G$, global attraction to $[b - 1, b]$ under (A) and (B),
Remark 2.1 symmetry simplifications, Remark 2.2 separation and circle-gluing properties for $G$,
and spatial reflection conjugacy.

## Main declarations

- `Papers.arxiv_2411_01495.intervalMap`, `Papers.arxiv_2411_01495.intervalMap_eq_self_iff`:
  the map $F(x) = x + b - g(x)$ and fixed-point characterization $F(x) = x \iff g(x) = b$.
- `Papers.arxiv_2411_01495.idealPiecewiseRotation`,
  `Papers.arxiv_2411_01495.idealPiecewiseRotation_coe_addCircle`: the piecewise translation
  $G(x) = x + b$ for $x < 0$ and $G(x) = x + b - 1$ for $x \ge 0$, inducing rotation by $b$ on
  $\mathrm{AddCircle}\,(1 : \mathbb{R})$.
- `Papers.arxiv_2411_01495.mapsTo_Icc_of_ab`,
  `Papers.arxiv_2411_01495.orbit_enters_Icc_of_ab`: forward invariance and global finite-time
  attraction into $[b - 1, b]$ under assumptions (A) and (B) alone.
- `Papers.arxiv_2411_01495.IsRotationMimickingMap`: membership $F \in \mathfrak{F}$ for rational
  rotation parameter $b = k/n$ ($0 < k < n$, $\gcd(k, n) = 1$) with critical points
  $y_- < 0 < y_+$ and tolerance $\varepsilon > 0$.
- `Papers.arxiv_2411_01495.IsRotationMimickingMap.mapsTo_Icc`,
  `Papers.arxiv_2411_01495.IsRotationMimickingMap.orbit_enters_Icc`: $[b - 1, b]$ is a
  globally attracting invariant interval for every $F \in \mathfrak{F}$.
- `Papers.arxiv_2411_01495.symmetric_reflection_properties`: Remark 2.1 symmetry simplifications
  under $g(-x) + g(x) = 1$.
- `Papers.arxiv_2411_01495.one_div_n_le_abs_idealPiecewiseRotation_iterate_sub`,
  `Papers.arxiv_2411_01495.idealPiecewiseRotation_iterate_period_n`,
  `Papers.arxiv_2411_01495.idealPiecewiseRotation_Icc_properties`: Remark 2.2 separation,
  periodicity, and circle-gluing properties of $G$ on $[b - 1, b)$ and $[b - 1, b]$.
- `Papers.arxiv_2411_01495.IsRotationMimickingMap.reflection`: spatial reflection conjugacy
  $x \mapsto -F(-x)$ sending $(k, n)$ to $(n - k, n)$.

## Source correspondence

- `rotation-arXiv.tex`, Section `sec-naa`:
  - Equation `(en1)` and fixed-point characterization (line 246):
    `Papers.arxiv_2411_01495.intervalMap`,
    `Papers.arxiv_2411_01495.intervalMap_eq_self_iff`
  - Assumptions `(aa)`, `(bb)`, `(cc)` (`\mathfrak{F}`):
    `Papers.arxiv_2411_01495.IsRotationMimickingMap`
  - Global trapping under `(aa)` and `(bb)` (lines 238–248):
    `Papers.arxiv_2411_01495.mapsTo_Icc_of_ab`,
    `Papers.arxiv_2411_01495.orbit_enters_Icc_of_ab`,
    `Papers.arxiv_2411_01495.IsRotationMimickingMap.mapsTo_Icc`,
    `Papers.arxiv_2411_01495.IsRotationMimickingMap.orbit_enters_Icc`
  - Remark `r1-sym`: `Papers.arxiv_2411_01495.symmetric_reflection_properties`
  - Equations `(en2)`, `(en3)` and Remark `Gi1n`:
    `Papers.arxiv_2411_01495.idealPiecewiseRotation`,
    `Papers.arxiv_2411_01495.idealPiecewiseRotation_coe_addCircle`,
    `Papers.arxiv_2411_01495.idealPiecewiseRotation_sub_intervalMap`,
    `Papers.arxiv_2411_01495.one_div_n_le_abs_idealPiecewiseRotation_iterate_sub`,
    `Papers.arxiv_2411_01495.idealPiecewiseRotation_iterate_period_n`,
    `Papers.arxiv_2411_01495.idealPiecewiseRotation_Icc_properties`

## Formalization notes

- **Schwarzian derivative exponent (`rotation-arXiv.tex:223`)**: the displayed formula for $SF$
  omits the exponent $2$ on $(F''/F')$, writing $SF = F'''/F' - \frac{3}{2}(F''/F')$ instead of
  the standard Schwarzian derivative $SF = F'''/F' - \frac{3}{2}(F''/F')^2$. Throughout this
  formalization (`IsRotationMimickingMap.neg_schwarzian`), we use the standard Schwarzian
  derivative from `Dynamics.schwarzian`.
- **Endpoint behavior in Remark 2.2 (`\label{Gi1n}`, `rotation-arXiv.tex:311-315`)**: Remark 2.2
  states $G^n(x) = x$ on $[b - 1, b]$ prior to gluing the endpoints. On $\mathbb{R}$ (with
  $G(0) = b - 1$), $G$ maps $[b - 1, b]$ into $[b - 1, b)$, so $G^n(x) = x$ holds on $[b - 1, b)$
  and $G^n(b) = b - 1$ (`idealPiecewiseRotation_Icc_properties`), while equality at $x = b$ holds
  after gluing $b - 1$ with $b$ in $\mathrm{AddCircle}\,(1 : \mathbb{R})$.
-/

public section

open Filter Topology Set Dynamics

namespace Papers.arxiv_2411_01495

/-- The interval map $F(x) = x + b - g(x)$ associated to parameter $b \in \mathbb{R}$ and
function $g : \mathbb{R} \to \mathbb{R}$. -/
@[expose] def intervalMap (b : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  x + b - g x

/-- Defining formula for `intervalMap`. -/
theorem intervalMap_def (b : ℝ) (g : ℝ → ℝ) :
    intervalMap b g = fun x ↦ x + b - g x := rfl

/-- Pointwise evaluation of `intervalMap`. -/
@[simp]
theorem intervalMap_apply (b : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    intervalMap b g x = x + b - g x := rfl

/-- Fixed-point characterization `F(x) = x ↔ g(x) = b` for `F(x) = x + b - g(x)`
(`rotation-arXiv.tex:246`). -/
theorem intervalMap_eq_self_iff (b : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    intervalMap b g x = x ↔ g x = b := by
  rw [intervalMap_apply]
  constructor <;> intro h <;> linarith

/-- The piecewise-linear comparison map $G(x) = x + b$ for $x < 0$ and $G(x) = x + b - 1$ for
$x \ge 0$, modeling a circle rotation by $b$ on $[b - 1, b)$. -/
@[expose] noncomputable def idealPiecewiseRotation (b : ℝ) (x : ℝ) : ℝ :=
  if x < 0 then x + b else x + b - 1

/-- Defining formula for `idealPiecewiseRotation`. -/
theorem idealPiecewiseRotation_def (b : ℝ) :
    idealPiecewiseRotation b = fun x ↦ if x < 0 then x + b else x + b - 1 := rfl

/-- Pointwise evaluation of `idealPiecewiseRotation` for $x < 0$. -/
@[simp]
theorem idealPiecewiseRotation_of_neg {b x : ℝ} (hx : x < 0) :
    idealPiecewiseRotation b x = x + b := by
  simp [idealPiecewiseRotation, hx]

/-- Pointwise evaluation of `idealPiecewiseRotation` for $x \ge 0$. -/
@[simp]
theorem idealPiecewiseRotation_of_nonneg {b x : ℝ} (hx : 0 ≤ x) :
    idealPiecewiseRotation b x = x + b - 1 := by
  simp [idealPiecewiseRotation, not_lt.mpr hx]

/-- Under the quotient map $\mathbb{R} \to \mathrm{AddCircle}\,(1 : \mathbb{R})$ gluing $b - 1$
with $b$, $G$ acts as translation by $b \pmod 1$ on all of $\mathbb{R}$. -/
theorem idealPiecewiseRotation_coe_addCircle (b x : ℝ) :
    have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    ((idealPiecewiseRotation b x : ℝ) : AddCircle (1 : ℝ)) =
      (x : AddCircle (1 : ℝ)) + (b : AddCircle (1 : ℝ)) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  by_cases hx : x < 0
  · rw [idealPiecewiseRotation_of_neg hx, AddCircle.coe_add]
  · rw [idealPiecewiseRotation_of_nonneg (not_lt.mp hx), sub_eq_add_neg,
      AddCircle.coe_add, AddCircle.coe_add, AddCircle.coe_neg, AddCircle.coe_period,
      neg_zero, add_zero]

/-- Correction difference $G(x) - F(x)$ away from $0$: equals $g(x)$ for $x < 0$ and $g(x) - 1$
for $x > 0$. -/
theorem idealPiecewiseRotation_sub_intervalMap (b : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    (x < 0 → idealPiecewiseRotation b x - intervalMap b g x = g x) ∧
      (0 < x → idealPiecewiseRotation b x - intervalMap b g x = g x - 1) := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · simp [hx]
  · simp [hx.le]

private lemma deriv_pos_of_ab {g : ℝ → ℝ} {yMinus yPlus : ℝ}
    (h_left : ∀ x < yMinus, 0 < deriv g x ∧ deriv g x < 1)
    (h_right : ∀ x > yPlus, 0 < deriv g x ∧ deriv g x < 1)
    (h_yMinus : deriv g yMinus = 1) (h_yPlus : deriv g yPlus = 1)
    (h_mid : ∀ x ∈ Set.Ioo yMinus yPlus, 1 < deriv g x) (x : ℝ) : 0 < deriv g x := by
  rcases lt_trichotomy x yMinus with hx1 | rfl | hx2
  · exact (h_left x hx1).1
  · rw [h_yMinus]; norm_num
  · rcases lt_trichotomy x yPlus with hx3 | rfl | hx4
    · exact zero_lt_one.trans (h_mid x ⟨hx2, hx3⟩)
    · rw [h_yPlus]; norm_num
    · exact (h_right x hx4).1

private lemma left_trapping_of_ab {b : ℝ} {g : ℝ → ℝ}
    (hg_mem : ∀ x : ℝ, g x ∈ Set.Ioo 0 1) (hg_mono : StrictMono g)
    (hb_lt1 : b < 1) (hg_bm1 : g (b - 1) < b) {x : ℝ} (hx : x ≤ b - 1) :
    x < intervalMap b g x ∧ intervalMap b g x ≤ b := by
  have h1 : g x ≤ g (b - 1) := hg_mono.monotone hx
  have h2 : 0 < g x := (hg_mem x).1
  simp only [intervalMap_apply]
  exact ⟨by linarith, by linarith⟩

private lemma right_trapping_of_ab {b : ℝ} {g : ℝ → ℝ}
    (hg_mem : ∀ x : ℝ, g x ∈ Set.Ioo 0 1) (hg_mono : StrictMono g)
    (hb_pos : 0 < b) (hg_b : b < g b) {x : ℝ} (hx : b ≤ x) :
    b - 1 ≤ intervalMap b g x ∧ intervalMap b g x < x := by
  have h1 : g b ≤ g x := hg_mono.monotone hx
  have h2 : g x < 1 := (hg_mem x).2
  simp only [intervalMap_apply]
  exact ⟨by linarith, by linarith⟩

/-- Forward invariance of $[b - 1, b]$ under $F(x) = x + b - g(x)$ assuming only (A) and (B)
(`rotation-arXiv.tex:238-245`). -/
theorem mapsTo_Icc_of_ab {b : ℝ} {g : ℝ → ℝ} {yMinus yPlus : ℝ}
    (hg_mem : ∀ x : ℝ, g x ∈ Set.Ioo 0 1) (hg_diff : Differentiable ℝ g)
    (hyMinus_gt : b - 1 < yMinus) (hyMinus_neg : yMinus < 0)
    (hyPlus_pos : 0 < yPlus) (hyPlus_lt : yPlus < b)
    (h_left : ∀ x < yMinus, 0 < deriv g x ∧ deriv g x < 1)
    (h_right : ∀ x > yPlus, 0 < deriv g x ∧ deriv g x < 1)
    (h_mid : ∀ x ∈ Set.Ioo yMinus yPlus, 1 < deriv g x)
    (hg_bm1 : g (b - 1) < b) (hg_b : b < g b) :
    Set.MapsTo (intervalMap b g) (Set.Icc (b - 1) b) (Set.Icc (b - 1) b) := by
  set F := intervalMap b g
  have hF_cont : Continuous F := (continuous_id.add continuous_const).sub hg_diff.continuous
  have hF_deriv : ∀ x : ℝ, deriv F x = 1 - deriv g x := fun x ↦
    (((hasDerivAt_id x).add_const b).sub (hg_diff x).hasDerivAt).deriv
  have hF_left : StrictMonoOn F (Set.Iic yMinus) :=
    strictMonoOn_of_deriv_pos (convex_Iic yMinus) hF_cont.continuousOn fun x hx ↦ by
      rw [interior_Iic] at hx; rw [hF_deriv]; linarith [(h_left x hx).2]
  have hF_mid : StrictAntiOn F (Set.Icc yMinus yPlus) :=
    strictAntiOn_of_deriv_neg (convex_Icc yMinus yPlus) hF_cont.continuousOn fun x hx ↦ by
      rw [interior_Icc] at hx; rw [hF_deriv]; linarith [h_mid x hx]
  have hF_right : StrictMonoOn F (Set.Ici yPlus) :=
    strictMonoOn_of_deriv_pos (convex_Ici yPlus) hF_cont.continuousOn fun x hx ↦ by
      rw [interior_Ici] at hx; rw [hF_deriv]; linarith [(h_right x hx).2]
  have hym_lt_yp : yMinus < yPlus := hyMinus_neg.trans hyPlus_pos
  have hF_bm1 : b - 1 < F (b - 1) := by simp only [F, intervalMap_apply]; linarith
  have hF_b : F b < b := by simp only [F, intervalMap_apply]; linarith
  have hF_yp : b - 1 < F yPlus := by
    simp only [F, intervalMap_apply]; linarith [(hg_mem yPlus).2]
  have hF_ym : F yMinus < b := by
    simp only [F, intervalMap_apply]; linarith [(hg_mem yMinus).1]
  intro x hx
  rcases le_or_gt x yMinus with hx1 | hx2
  · have h1 := hF_left.monotoneOn hyMinus_gt.le hx1 hx.1
    have h2 := hF_left.monotoneOn hx1 le_rfl hx1
    exact ⟨by linarith, by linarith⟩
  · rcases le_or_gt x yPlus with hx3 | hx4
    · have h1 := hF_mid.antitoneOn ⟨hx2.le, hx3⟩ ⟨hym_lt_yp.le, le_rfl⟩ hx3
      have h2 := hF_mid.antitoneOn ⟨le_rfl, hym_lt_yp.le⟩ ⟨hx2.le, hx3⟩ hx2.le
      exact ⟨by linarith, by linarith⟩
    · have h1 := hF_right.monotoneOn le_rfl hx4.le hx4.le
      have h2 := hF_right.monotoneOn hx4.le hyPlus_lt.le hx.2
      exact ⟨by linarith, by linarith⟩

/-- Global finite-time attraction into $[b - 1, b]$ for $F(x) = x + b - g(x)$ assuming only (A)
and (B) (`rotation-arXiv.tex:246-248`). -/
theorem orbit_enters_Icc_of_ab {b : ℝ} {g : ℝ → ℝ} {yMinus yPlus : ℝ}
    (hg_mem : ∀ x : ℝ, g x ∈ Set.Ioo 0 1) (hg_diff : Differentiable ℝ g)
    (hyMinus_gt : b - 1 < yMinus) (hyMinus_neg : yMinus < 0)
    (hyPlus_pos : 0 < yPlus) (hyPlus_lt : yPlus < b)
    (h_left : ∀ x < yMinus, 0 < deriv g x ∧ deriv g x < 1)
    (h_right : ∀ x > yPlus, 0 < deriv g x ∧ deriv g x < 1)
    (h_yMinus : deriv g yMinus = 1) (h_yPlus : deriv g yPlus = 1)
    (h_mid : ∀ x ∈ Set.Ioo yMinus yPlus, 1 < deriv g x)
    (hg_bm1 : g (b - 1) < b) (hg_b : b < g b) :
    ∀ x : ℝ, ∃ N : ℕ, ∀ m ≥ N, (intervalMap b g)^[m] x ∈ Set.Icc (b - 1) b := by
  have hF_cont : Continuous (intervalMap b g) :=
    (continuous_id.add continuous_const).sub hg_diff.continuous
  have hg_mono : StrictMono g :=
    strictMono_of_deriv_pos (deriv_pos_of_ab h_left h_right h_yMinus h_yPlus h_mid)
  have hmaps := mapsTo_Icc_of_ab hg_mem hg_diff hyMinus_gt hyMinus_neg hyPlus_pos hyPlus_lt
    h_left h_right h_mid hg_bm1 hg_b
  exact Dynamics.orbit_enters_Icc hF_cont hmaps
    (fun _ hx ↦ left_trapping_of_ab hg_mem hg_mono (by linarith) hg_bm1 hx)
    (fun _ hx ↦ right_trapping_of_ab hg_mem hg_mono (by linarith) hg_b hx)

/-- Standing hypotheses defining the class $\mathfrak{F}$ of smooth maps
$F(x) = x + \frac{k}{n} - g(x)$ mimicking a rational circle rotation by $b = k/n$
($0 < k < n$, $\gcd(k, n) = 1$). -/
structure IsRotationMimickingMap (k n : ℕ) (g : ℝ → ℝ) (yMinus yPlus ε : ℝ) : Prop where
  k_pos : 0 < k
  k_lt_n : k < n
  coprime_kn : Nat.Coprime k n
  g_mem_Ioo : ∀ x : ℝ, g x ∈ Set.Ioo 0 1
  g_contDiff : ContDiff ℝ 3 g
  neg_schwarzian : HasNegSchwarzianOn (intervalMap ((k : ℝ) / (n : ℝ)) g) Set.univ
  yMinus_gt : (k : ℝ) / (n : ℝ) - 1 < yMinus
  yMinus_neg : yMinus < 0
  yPlus_pos : 0 < yPlus
  yPlus_lt : yPlus < (k : ℝ) / (n : ℝ)
  deriv_g_lt_one_left : ∀ x < yMinus, 0 < deriv g x ∧ deriv g x < 1
  deriv_g_lt_one_right : ∀ x > yPlus, 0 < deriv g x ∧ deriv g x < 1
  deriv_g_yMinus : deriv g yMinus = 1
  deriv_g_yPlus : deriv g yPlus = 1
  deriv_g_gt_one_mid : ∀ x ∈ Set.Ioo yMinus yPlus, 1 < deriv g x
  g_b_sub_one_lt : g ((k : ℝ) / (n : ℝ) - 1) < (k : ℝ) / (n : ℝ)
  b_lt_g_b : (k : ℝ) / (n : ℝ) < g ((k : ℝ) / (n : ℝ))
  eps_pos : 0 < ε
  g_lt_eps : ∀ x < -(1 / (2 * (n : ℝ))), g x < ε
  one_sub_eps_lt_g : ∀ x > 1 / (2 * (n : ℝ)), 1 - ε < g x
  c3_first : ((n : ℝ) - 1) * ε < 1 - g yPlus
  c3_second : ((n : ℝ) - 1) * ε < 1 / (2 * (n : ℝ)) - (1 - g yPlus + yPlus)
  c4_first : ((n : ℝ) - 1) * ε < g yMinus
  c4_second : ((n : ℝ) - 1) * ε < 1 / (2 * (n : ℝ)) - (g yMinus - yMinus)

namespace IsRotationMimickingMap

variable {k n : ℕ} {g : ℝ → ℝ} {yMinus yPlus ε : ℝ}

/-- We have $2 \le n$ whenever $0 < k < n$. -/
theorem two_le_n (h : IsRotationMimickingMap k n g yMinus yPlus ε) : 2 ≤ n := by
  have := h.k_pos; have := h.k_lt_n; omega

/-- Positivity of $(n : \mathbb{R})$. -/
theorem n_pos (h : IsRotationMimickingMap k n g yMinus yPlus ε) : (0 : ℝ) < (n : ℝ) := by
  exact_mod_cast (lt_trans h.k_pos h.k_lt_n)

/-- The rational parameter $b = k/n$ lies in $(0, 1)$. -/
theorem b_mem_Ioo (h : IsRotationMimickingMap k n g yMinus yPlus ε) :
    (k : ℝ) / (n : ℝ) ∈ Set.Ioo 0 1 :=
  ⟨div_pos (by exact_mod_cast h.k_pos) h.n_pos,
    (div_lt_one h.n_pos).mpr (by exact_mod_cast h.k_lt_n)⟩

/-- $g$ has strictly positive derivative everywhere on $\mathbb{R}$. -/
theorem deriv_g_pos (h : IsRotationMimickingMap k n g yMinus yPlus ε) (x : ℝ) : 0 < deriv g x :=
  deriv_pos_of_ab h.deriv_g_lt_one_left h.deriv_g_lt_one_right
    h.deriv_g_yMinus h.deriv_g_yPlus h.deriv_g_gt_one_mid x

/-- $g$ is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_g (h : IsRotationMimickingMap k n g yMinus yPlus ε) : StrictMono g :=
  strictMono_of_deriv_pos fun x ↦ h.deriv_g_pos x

/-- $F = \mathrm{intervalMap}\,(k/n)\,g$ is $C^3$ on $\mathbb{R}$. -/
theorem contDiff_F (h : IsRotationMimickingMap k n g yMinus yPlus ε) :
    ContDiff ℝ 3 (intervalMap ((k : ℝ) / (n : ℝ)) g) :=
  (contDiff_id.add contDiff_const).sub h.g_contDiff

/-- $F$ is continuous on $\mathbb{R}$. -/
theorem continuous_F (h : IsRotationMimickingMap k n g yMinus yPlus ε) :
    Continuous (intervalMap ((k : ℝ) / (n : ℝ)) g) :=
  h.contDiff_F.continuous

/-- $F$ is everywhere differentiable on $\mathbb{R}$. -/
theorem differentiable_F (h : IsRotationMimickingMap k n g yMinus yPlus ε) :
    Differentiable ℝ (intervalMap ((k : ℝ) / (n : ℝ)) g) :=
  h.contDiff_F.differentiable (by norm_num)

/-- Derivative formula $F'(x) = 1 - g'(x)$. -/
theorem deriv_F (h : IsRotationMimickingMap k n g yMinus yPlus ε) (x : ℝ) :
    deriv (intervalMap ((k : ℝ) / (n : ℝ)) g) x = 1 - deriv g x := by
  have hg : DifferentiableAt ℝ g x := (h.g_contDiff.differentiable (by norm_num)).differentiableAt
  exact (((hasDerivAt_id x).add_const ((k : ℝ) / (n : ℝ))).sub hg.hasDerivAt).deriv

/-- Derivative bounds on the first lap $(-\infty, y_-)$: $0 < F'(x) < 1$. -/
theorem deriv_F_Ioo_left (h : IsRotationMimickingMap k n g yMinus yPlus ε) {x : ℝ}
    (hx : x < yMinus) :
    0 < deriv (intervalMap ((k : ℝ) / (n : ℝ)) g) x ∧
      deriv (intervalMap ((k : ℝ) / (n : ℝ)) g) x < 1 := by
  rw [h.deriv_F]; exact ⟨by linarith [(h.deriv_g_lt_one_left x hx).2],
    by linarith [(h.deriv_g_lt_one_left x hx).1]⟩

/-- Derivative bounds on the third lap $(y_+, \infty)$: $0 < F'(x) < 1$. -/
theorem deriv_F_Ioo_right (h : IsRotationMimickingMap k n g yMinus yPlus ε) {x : ℝ}
    (hx : yPlus < x) :
    0 < deriv (intervalMap ((k : ℝ) / (n : ℝ)) g) x ∧
      deriv (intervalMap ((k : ℝ) / (n : ℝ)) g) x < 1 := by
  rw [h.deriv_F]; exact ⟨by linarith [(h.deriv_g_lt_one_right x hx).2],
    by linarith [(h.deriv_g_lt_one_right x hx).1]⟩

/-- Negative derivative on the second lap $(y_-, y_+)$: $F'(x) < 0$. -/
theorem deriv_F_neg_mid (h : IsRotationMimickingMap k n g yMinus yPlus ε) {x : ℝ}
    (hx : x ∈ Set.Ioo yMinus yPlus) :
    deriv (intervalMap ((k : ℝ) / (n : ℝ)) g) x < 0 := by
  rw [h.deriv_F]; linarith [h.deriv_g_gt_one_mid x hx]

/-- Characterization of critical points of $F$: $F'(x) = 0 \iff x = y_- \lor x = y_+$. -/
theorem deriv_F_eq_zero_iff (h : IsRotationMimickingMap k n g yMinus yPlus ε) (x : ℝ) :
    deriv (intervalMap ((k : ℝ) / (n : ℝ)) g) x = 0 ↔ x = yMinus ∨ x = yPlus := by
  constructor
  · intro h0
    rcases lt_trichotomy x yMinus with hx1 | rfl | hx2
    · linarith [(h.deriv_F_Ioo_left hx1).1]
    · exact Or.inl rfl
    · rcases lt_trichotomy x yPlus with hx3 | rfl | hx4
      · linarith [h.deriv_F_neg_mid ⟨hx2, hx3⟩]
      · exact Or.inr rfl
      · linarith [(h.deriv_F_Ioo_right hx4).1]
  · rintro (rfl | rfl)
    · rw [h.deriv_F, h.deriv_g_yMinus, sub_self]
    · rw [h.deriv_F, h.deriv_g_yPlus, sub_self]

/-- $F$ is strictly increasing on $(-\infty, y_-]$. -/
theorem strictMonoOn_F_left (h : IsRotationMimickingMap k n g yMinus yPlus ε) :
    StrictMonoOn (intervalMap ((k : ℝ) / (n : ℝ)) g) (Set.Iic yMinus) := by
  refine strictMonoOn_of_deriv_pos (convex_Iic yMinus) h.continuous_F.continuousOn fun x hx ↦ ?_
  rw [interior_Iic] at hx
  exact (h.deriv_F_Ioo_left hx).1

/-- $F$ is strictly decreasing on $[y_-, y_+]$. -/
theorem strictAntiOn_F_mid (h : IsRotationMimickingMap k n g yMinus yPlus ε) :
    StrictAntiOn (intervalMap ((k : ℝ) / (n : ℝ)) g) (Set.Icc yMinus yPlus) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc yMinus yPlus) h.continuous_F.continuousOn
    fun x hx ↦ ?_
  rw [interior_Icc] at hx
  exact h.deriv_F_neg_mid hx

/-- $F$ is strictly increasing on $[y_+, \infty)$. -/
theorem strictMonoOn_F_right (h : IsRotationMimickingMap k n g yMinus yPlus ε) :
    StrictMonoOn (intervalMap ((k : ℝ) / (n : ℝ)) g) (Set.Ici yPlus) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici yPlus) h.continuous_F.continuousOn fun x hx ↦ ?_
  rw [interior_Ici] at hx
  exact (h.deriv_F_Ioo_right hx).1

/-- Global displacement bound $|F(x) - x| \le 1$ for all $x \in \mathbb{R}$. -/
theorem abs_F_sub_self_le_one (h : IsRotationMimickingMap k n g yMinus yPlus ε) (x : ℝ) :
    |intervalMap ((k : ℝ) / (n : ℝ)) g x - x| ≤ 1 := by
  have hb := h.b_mem_Ioo
  have hg := h.g_mem_Ioo x
  rw [intervalMap_apply, abs_le]
  exact ⟨by linarith [hb.1, hg.2], by linarith [hb.2, hg.1]⟩

/-- Leftward inward drift on $(-\infty, b - 1]$: $x < F(x) \le b$. -/
theorem left_trapping (h : IsRotationMimickingMap k n g yMinus yPlus ε) {x : ℝ}
    (hx : x ≤ (k : ℝ) / (n : ℝ) - 1) :
    x < intervalMap ((k : ℝ) / (n : ℝ)) g x ∧
      intervalMap ((k : ℝ) / (n : ℝ)) g x ≤ (k : ℝ) / (n : ℝ) :=
  left_trapping_of_ab h.g_mem_Ioo h.strictMono_g h.b_mem_Ioo.2 h.g_b_sub_one_lt hx

/-- Rightward inward drift on $[b, \infty)$: $b - 1 \le F(x) < x$. -/
theorem right_trapping (h : IsRotationMimickingMap k n g yMinus yPlus ε) {x : ℝ}
    (hx : (k : ℝ) / (n : ℝ) ≤ x) :
    (k : ℝ) / (n : ℝ) - 1 ≤ intervalMap ((k : ℝ) / (n : ℝ)) g x ∧
      intervalMap ((k : ℝ) / (n : ℝ)) g x < x :=
  right_trapping_of_ab h.g_mem_Ioo h.strictMono_g h.b_mem_Ioo.1 h.b_lt_g_b hx

/-- Forward invariance of $[b - 1, b]$ under $F$ (`F([b - 1, b]) ⊆ [b - 1, b]`). -/
theorem mapsTo_Icc (h : IsRotationMimickingMap k n g yMinus yPlus ε) :
    Set.MapsTo (intervalMap ((k : ℝ) / (n : ℝ)) g)
      (Set.Icc ((k : ℝ) / (n : ℝ) - 1) ((k : ℝ) / (n : ℝ)))
      (Set.Icc ((k : ℝ) / (n : ℝ) - 1) ((k : ℝ) / (n : ℝ))) :=
  mapsTo_Icc_of_ab h.g_mem_Ioo (h.g_contDiff.differentiable (by norm_num))
    h.yMinus_gt h.yMinus_neg h.yPlus_pos h.yPlus_lt
    h.deriv_g_lt_one_left h.deriv_g_lt_one_right h.deriv_g_gt_one_mid
    h.g_b_sub_one_lt h.b_lt_g_b

/-- Global finite-time attraction into $[b - 1, b]$ for every trajectory of $F$. -/
theorem orbit_enters_Icc (h : IsRotationMimickingMap k n g yMinus yPlus ε) (x : ℝ) :
    ∃ N : ℕ, ∀ m ≥ N,
      (intervalMap ((k : ℝ) / (n : ℝ)) g)^[m] x ∈
        Set.Icc ((k : ℝ) / (n : ℝ) - 1) ((k : ℝ) / (n : ℝ)) :=
  orbit_enters_Icc_of_ab h.g_mem_Ioo (h.g_contDiff.differentiable (by norm_num))
    h.yMinus_gt h.yMinus_neg h.yPlus_pos h.yPlus_lt
    h.deriv_g_lt_one_left h.deriv_g_lt_one_right h.deriv_g_yMinus h.deriv_g_yPlus
    h.deriv_g_gt_one_mid h.g_b_sub_one_lt h.b_lt_g_b x

/-- Spatial reflection conjugacy: if $F \in \mathfrak{F}$ for $(k, n, g, y_-, y_+, \varepsilon)$,
then $\widetilde{F}(x) = -F(-x)$ belongs to $\mathfrak{F}$ for
$(n - k, n, x \mapsto 1 - g(-x), -y_+, -y_-, \varepsilon)$. -/
theorem reflection (h : IsRotationMimickingMap k n g yMinus yPlus ε) :
    IsRotationMimickingMap (n - k) n (fun x ↦ 1 - g (-x)) (-yPlus) (-yMinus) ε := by
  have hk_lt_n := h.k_lt_n
  have hn_pos := h.n_pos
  have hb_eq : ((n - k : ℕ) : ℝ) / (n : ℝ) = 1 - (k : ℝ) / (n : ℝ) := by
    rw [Nat.cast_sub hk_lt_n.le, sub_div, div_self hn_pos.ne']
  have hF_conj : intervalMap (((n - k : ℕ) : ℝ) / (n : ℝ)) (fun x ↦ 1 - g (-x)) =
      fun x ↦ -intervalMap ((k : ℝ) / (n : ℝ)) g (-x) := by
    ext x
    simp only [intervalMap_apply, hb_eq]
    ring
  have hd_g : ∀ x : ℝ, deriv (fun t ↦ 1 - g (-t)) x = deriv g (-x) := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ ↦ -t) (-1) x := (hasDerivAt_id x).neg
    have hg_diff : DifferentiableAt ℝ g (-x) :=
      (h.g_contDiff.differentiable (by norm_num)).differentiableAt
    have h2 : HasDerivAt (fun t : ℝ ↦ 1 - g (-t)) (0 - deriv g (-x) * (-1)) x :=
      (hasDerivAt_const x (1 : ℝ)).sub (hg_diff.hasDerivAt.comp x h1)
    simpa using h2.deriv
  refine
    { k_pos := Nat.sub_pos_of_lt hk_lt_n
      k_lt_n := Nat.sub_lt (lt_trans h.k_pos hk_lt_n) h.k_pos
      coprime_kn := (Nat.coprime_self_sub_left hk_lt_n.le).mpr h.coprime_kn
      g_mem_Ioo := fun x ↦ ⟨by linarith [(h.g_mem_Ioo (-x)).2], by linarith [(h.g_mem_Ioo (-x)).1]⟩
      g_contDiff := contDiff_const.sub (h.g_contDiff.comp contDiff_neg)
      neg_schwarzian := by
        rw [hF_conj]
        exact hasNegSchwarzianOn_conj_neg h.neg_schwarzian
      yMinus_gt := by rw [hb_eq]; linarith [h.yPlus_lt]
      yMinus_neg := neg_lt_zero.mpr h.yPlus_pos
      yPlus_pos := neg_pos.mpr h.yMinus_neg
      yPlus_lt := by rw [hb_eq]; linarith [h.yMinus_gt]
      deriv_g_lt_one_left := fun x hx ↦ by
        rw [hd_g]; exact h.deriv_g_lt_one_right (-x) (by linarith)
      deriv_g_lt_one_right := fun x hx ↦ by
        rw [hd_g]; exact h.deriv_g_lt_one_left (-x) (by linarith)
      deriv_g_yMinus := by rw [hd_g, neg_neg, h.deriv_g_yPlus]
      deriv_g_yPlus := by rw [hd_g, neg_neg, h.deriv_g_yMinus]
      deriv_g_gt_one_mid := fun x hx ↦ by
        rw [hd_g]; exact h.deriv_g_gt_one_mid (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
      g_b_sub_one_lt := by
        rw [hb_eq, show 1 - (k : ℝ) / (n : ℝ) - 1 = -((k : ℝ) / (n : ℝ)) by ring, neg_neg]
        linarith [h.b_lt_g_b]
      b_lt_g_b := by
        rw [hb_eq, show -(1 - (k : ℝ) / (n : ℝ)) = (k : ℝ) / (n : ℝ) - 1 by ring]
        linarith [h.g_b_sub_one_lt]
      eps_pos := h.eps_pos
      g_lt_eps := fun x hx ↦ by
        linarith [h.one_sub_eps_lt_g (-x) (by linarith)]
      one_sub_eps_lt_g := fun x hx ↦ by
        linarith [h.g_lt_eps (-x) (by linarith)]
      c3_first := by simpa [neg_neg] using h.c4_first
      c3_second := by
        have h4 := h.c4_second
        have heq : 1 - (1 - g (- -yMinus)) + -yMinus = g yMinus - yMinus := by
          rw [neg_neg]; ring
        linarith
      c4_first := by simpa [neg_neg] using h.c3_first
      c4_second := by
        have h3 := h.c3_second
        have heq : 1 - g (- -yPlus) - -yPlus = 1 - g yPlus + yPlus := by
          rw [neg_neg]; ring
        linarith }

end IsRotationMimickingMap

/-- **Remark 2.1 (`r1-sym`)**: under the odd-half symmetry $g(-x) + g(x) = 1$,
1. $y_- = -y_+$;
2. condition (C1) ($g(x) < \varepsilon$ for $x < -\frac{1}{2n}$) is equivalent to condition (C2)
   ($g(x) > 1 - \varepsilon$ for $x > \frac{1}{2n}$);
3. condition (C3) is equivalent to condition (C4) when $y_- = -y_+$. -/
theorem symmetric_reflection_properties {g : ℝ → ℝ} {yMinus yPlus ε : ℝ} {n : ℕ}
    (hsym : ∀ x : ℝ, g (-x) + g x = 1)
    (hg_diff : Differentiable ℝ g)
    (hyPlus_pos : 0 < yPlus)
    (hyPlus_deriv : deriv g yPlus = 1)
    (h_left : ∀ x < yMinus, deriv g x < 1)
    (h_mid : ∀ x ∈ Set.Ioo yMinus yPlus, 1 < deriv g x) :
    yMinus = -yPlus ∧
      ((∀ x < -(1 / (2 * (n : ℝ))), g x < ε) ↔
        (∀ x > 1 / (2 * (n : ℝ)), 1 - ε < g x)) ∧
      ((((n : ℝ) - 1) * ε < 1 - g yPlus ∧
          ((n : ℝ) - 1) * ε < 1 / (2 * (n : ℝ)) - (1 - g yPlus + yPlus)) ↔
        (((n : ℝ) - 1) * ε < g (-yPlus) ∧
          ((n : ℝ) - 1) * ε < 1 / (2 * (n : ℝ)) - (g (-yPlus) - (-yPlus)))) := by
  have hd_sym : ∀ x : ℝ, deriv g (-x) = deriv g x := by
    intro x
    have hneg : HasDerivAt (fun t : ℝ ↦ g (-t)) (deriv g (-x) * -1) x :=
      (hg_diff (-x)).hasDerivAt.comp x (hasDerivAt_id x).neg
    have h1 : HasDerivAt (fun t : ℝ ↦ g (-t) + g t) (deriv g (-x) * -1 + deriv g x) x :=
      hneg.add (hg_diff x).hasDerivAt
    have h2 : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 x := hasDerivAt_const x (1 : ℝ)
    have heq : (fun t : ℝ ↦ g (-t) + g t) = fun _ : ℝ ↦ (1 : ℝ) := funext hsym
    rw [heq] at h1
    have := h1.unique h2
    linarith
  have hy_eq : yMinus = -yPlus := by
    rcases lt_trichotomy yMinus (-yPlus) with hlt | heq | hgt
    · have h1 : 1 < deriv g (-yPlus) := h_mid (-yPlus) ⟨hlt, by linarith⟩
      rw [hd_sym, hyPlus_deriv] at h1
      linarith
    · exact heq
    · have h1 : deriv g (-yPlus) < 1 := h_left (-yPlus) hgt
      rw [hd_sym, hyPlus_deriv] at h1
      linarith
  refine ⟨hy_eq, ?_, ?_⟩
  · constructor
    · intro hc1 x hx
      have h1 := hc1 (-x) (by linarith)
      linarith [hsym x]
    · intro hc2 x hx
      have h1 := hc2 (-x) (by linarith)
      have h2 := hsym (-x)
      rw [neg_neg] at h2
      linarith
  · have hsym_yp : g (-yPlus) = 1 - g yPlus := by linarith [hsym yPlus]
    rw [hsym_yp, sub_neg_eq_add]

private lemma idealPiecewiseRotation_iterate_shift {b : ℝ} (m : ℕ) (x : ℝ) :
    ∃ q : ℤ, (idealPiecewiseRotation b)^[m] x = x + (m : ℤ) * b - q := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨q, hq⟩ := ih
    rw [Function.iterate_succ_apply']
    by_cases hneg : (idealPiecewiseRotation b)^[m] x < 0
    · rw [idealPiecewiseRotation_of_neg hneg, hq]
      exact ⟨q, by push_cast; ring⟩
    · rw [idealPiecewiseRotation_of_nonneg (not_lt.mp hneg), hq]
      exact ⟨q + 1, by push_cast; ring⟩

private lemma abs_idealPiecewiseRotation_iterate_sub_ge {k n : ℕ}
    (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime k n)
    (x : ℝ) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ n - 1) :
    1 / (n : ℝ) ≤ |(idealPiecewiseRotation ((k : ℝ) / (n : ℝ)))^[i] x - x| := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_trans hk hkn)
  obtain ⟨q, hq⟩ := idealPiecewiseRotation_iterate_shift (b := (k : ℝ) / (n : ℝ)) i x
  rw [hq]
  have hdiff : x + (i : ℤ) * ((k : ℝ) / (n : ℝ)) - (q : ℝ) - x =
      (((i : ℤ) * (k : ℤ) - q * (n : ℤ) : ℤ) : ℝ) / (n : ℝ) := by
    push_cast
    field_simp
    ring
  rw [hdiff, abs_div, abs_of_pos hn_pos, div_le_div_iff_of_pos_right hn_pos]
  have hne : (i : ℤ) * (k : ℤ) - q * (n : ℤ) ≠ 0 := by
    intro heq
    have hdvd : (n : ℤ) ∣ (i : ℤ) * (k : ℤ) := ⟨q, by linarith⟩
    have hdvd_nat : n ∣ i * k := by exact_mod_cast hdvd
    have hdvd_i : n ∣ i := hcop.symm.dvd_of_dvd_mul_right hdvd_nat
    have hn_le_i : n ≤ i := Nat.le_of_dvd hi1 hdvd_i
    omega
  have habs_ge1 : (1 : ℤ) ≤ |(i : ℤ) * (k : ℤ) - q * (n : ℤ)| := Int.one_le_abs hne
  exact_mod_cast habs_ge1

private lemma idealPiecewiseRotation_mapsTo_Icc_Ico {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    Set.MapsTo (idealPiecewiseRotation b) (Set.Icc (b - 1) b) (Set.Ico (b - 1) b) := by
  intro x hx
  rw [Set.mem_Icc] at hx
  rw [Set.mem_Ico]
  by_cases hx0 : x < 0
  · rw [idealPiecewiseRotation_of_neg hx0]
    exact ⟨by linarith, by linarith⟩
  · rw [idealPiecewiseRotation_of_nonneg (not_lt.mp hx0)]
    exact ⟨by linarith [not_lt.mp hx0], by linarith⟩

/-- **Remark 2.2 (`Gi1n`)**: for $b = k/n$ with $0 < k < n$ and $\gcd(k, n) = 1$,
$G = \mathrm{idealPiecewiseRotation}\,b$ preserves $[b - 1, b)$, satisfies $G^n(x) = x$ on
$[b - 1, b)$, and satisfies $|G^i(x) - x| \ge \frac{1}{n}$ for all $x \in [b - 1, b)$ and
$1 \le i \le n - 1$. -/
theorem idealPiecewiseRotation_iterate_period_n {k n : ℕ}
    (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime k n) :
    let b : ℝ := (k : ℝ) / (n : ℝ)
    let G := idealPiecewiseRotation b
    Set.MapsTo G (Set.Ico (b - 1) b) (Set.Ico (b - 1) b) ∧
      (∀ x ∈ Set.Ico (b - 1) b, G^[n] x = x) ∧
      (∀ x ∈ Set.Ico (b - 1) b, ∀ i : ℕ, 1 ≤ i → i ≤ n - 1 → 1 / (n : ℝ) ≤ |G^[i] x - x|) := by
  intro b G
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_trans hk hkn)
  have hb_pos : 0 < b := div_pos (by exact_mod_cast hk) hn_pos
  have hb_lt1 : b < 1 := (div_lt_one hn_pos).mpr (by exact_mod_cast hkn)
  have hmaps : Set.MapsTo G (Set.Ico (b - 1) b) (Set.Ico (b - 1) b) :=
    fun x hx ↦ idealPiecewiseRotation_mapsTo_Icc_Ico hb_pos hb_lt1 (Ico_subset_Icc_self hx)
  refine ⟨hmaps, ?_, fun x _ i hi1 hi2 ↦
    abs_idealPiecewiseRotation_iterate_sub_ge hk hkn hcop x hi1 hi2⟩
  intro x hx
  obtain ⟨q, hq⟩ := idealPiecewiseRotation_iterate_shift (b := b) n x
  have hmem : G^[n] x ∈ Set.Ico (b - 1) b := hmaps.iterate n hx
  have hnb : (n : ℤ) * b = (k : ℝ) := by
    dsimp [b]; push_cast; field_simp
  rw [hq, hnb] at hmem ⊢
  rw [Set.mem_Ico] at hx hmem
  have hq_lt : (q : ℝ) < (k : ℝ) + 1 := by linarith [hx.2, hmem.1]
  have hq_gt : (k : ℝ) - 1 < (q : ℝ) := by linarith [hx.1, hmem.2]
  have hq_le_k : q ≤ (k : ℤ) := Int.lt_add_one_iff.mp (by exact_mod_cast hq_lt)
  have hk_le_q : (k : ℤ) ≤ q := Int.lt_add_one_iff.mp (by
    have : ((k : ℤ) : ℝ) < ((q + 1 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this)
  have hq_eq : q = (k : ℤ) := by omega
  subst hq_eq
  push_cast
  ring

/-- Lower bound $\frac{1}{n} \le |G^i(x) - x|$ for $x \in [b - 1, b)$ and $1 \le i \le n - 1$. -/
theorem one_div_n_le_abs_idealPiecewiseRotation_iterate_sub {k n : ℕ}
    (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime k n)
    {x : ℝ} (hx : x ∈ Set.Ico ((k : ℝ) / (n : ℝ) - 1) ((k : ℝ) / (n : ℝ)))
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ n - 1) :
    1 / (n : ℝ) ≤ |(idealPiecewiseRotation ((k : ℝ) / (n : ℝ)))^[i] x - x| :=
  (idealPiecewiseRotation_iterate_period_n hk hkn hcop).2.2 x hx i hi1 hi2

/-- **Remark 2.2 (`Gi1n`, closed-interval and circle-gluing properties)**: for $b = k/n$ with
$0 < k < n$ and $\gcd(k, n) = 1$, $G = \mathrm{idealPiecewiseRotation}\,b$ maps $[b - 1, b]$ into
$[b - 1, b)$, satisfies $|G^i(x) - x| \ge \frac{1}{n}$ for all $x \in [b - 1, b]$ and
$1 \le i \le n - 1$, maps the right endpoint $b$ to $G^n(b) = b - 1$ on $\mathbb{R}$, and
satisfies $G^n(x) = x$ on all of $[b - 1, b]$ after gluing $b - 1$ with $b$ in
$\mathrm{AddCircle}\,(1 : \mathbb{R})$ (`rotation-arXiv.tex:307-316`). -/
theorem idealPiecewiseRotation_Icc_properties {k n : ℕ}
    (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime k n) :
    let b : ℝ := (k : ℝ) / (n : ℝ)
    let G := idealPiecewiseRotation b
    Set.MapsTo G (Set.Icc (b - 1) b) (Set.Ico (b - 1) b) ∧
      (∀ x ∈ Set.Icc (b - 1) b, ∀ i : ℕ, 1 ≤ i → i ≤ n - 1 → 1 / (n : ℝ) ≤ |G^[i] x - x|) ∧
      G^[n] b = b - 1 ∧
      (∀ x ∈ Set.Icc (b - 1) b,
        have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
        ((G^[n] x : ℝ) : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ))) := by
  intro b G
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_trans hk hkn)
  have hb_pos : 0 < b := div_pos (by exact_mod_cast hk) hn_pos
  have hb_lt1 : b < 1 := (div_lt_one hn_pos).mpr (by exact_mod_cast hkn)
  have hGn_b : G^[n] b = b - 1 := by
    have hGb : G b = G (b - 1) := by
      dsimp [G]
      rw [idealPiecewiseRotation_of_nonneg hb_pos.le,
        idealPiecewiseRotation_of_neg (by linarith : b - 1 < 0)]
      ring
    have hn_ge1 : 1 ≤ n := lt_trans hk hkn
    rw [← Nat.sub_add_cancel hn_ge1, Function.iterate_succ_apply, hGb,
      ← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hn_ge1]
    exact (idealPiecewiseRotation_iterate_period_n hk hkn hcop).2.1 (b - 1)
      ⟨le_rfl, by linarith⟩
  refine ⟨idealPiecewiseRotation_mapsTo_Icc_Ico hb_pos hb_lt1,
    fun x _ i hi1 hi2 ↦ abs_idealPiecewiseRotation_iterate_sub_ge hk hkn hcop x hi1 hi2,
    hGn_b, fun x hx ↦ ?_⟩
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  rcases lt_or_eq_of_le hx.2 with hxb | rfl
  · rw [(idealPiecewiseRotation_iterate_period_n hk hkn hcop).2.1 x ⟨hx.1, hxb⟩]
  · rw [hGn_b, sub_eq_add_neg, AddCircle.coe_add, AddCircle.coe_neg, AddCircle.coe_period,
      neg_zero, add_zero]

end Papers.arxiv_2411_01495
