

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted from Yuki Haruyama, Hiroyuki Takamura (https://arxiv.org/abs/2404.06274v2); copyright
   (c) 2024 the author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv-2404.06274/README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.FDeriv.Prod
/-!
# Quasilinear 1D Wave Preliminaries: Solution Predicates, Scaling, and Finite Propagation Speed
Analytical foundations for 1D quasilinear wave equations with spatial-derivative and
time-derivative power nonlinearities:
1. **Classical Solution Predicates (`[0, T)` and `[0, T]`) and Scaling**:
   `IsSpaceDerivWaveSolOn`, `IsSpaceDerivWaveSolOnIcc`, `IsTimeDerivWaveSolOn`, and
   `IsTimeDerivWaveSolOnIcc` formalize $C^2$ solutions to
   $v_{tt} - v_{xx} = A |v_x|^{p-2} v_x v_{xx}$ and $v_{tt} - v_{xx} = A |v_t|^{p-2} v_t v_{tt}$,
   with `.scale` and `.scale_eps` reducing any $A > 0$ to $A = p$ for $p > 1$.
2. **Exact Energy–Flux Pairs**: `hasDerivAt_abs_rpow` and `hasDerivAt_id_mul_abs_rpow` prove global
   differentiability on $\mathbb{R}$ for $p > 1$, yielding `spaceFlux`, `spaceEnergyPot`, and
   `timeEnergyPot`.
3. **Finite Propagation Speed**: backward-cone energy bootstrapping proves `eq_zero_of_abs_gt`,
   `deriv_*_eq_zero_of_abs_gt`, and `tsupport_subset_closedBall` ($p > 1$, $A \ge 0$).
4. **Witnesses and Bump Data**: `spaceDerivWaveBenchmark`, `timeDerivWaveBenchmark`,
   `unitBumpData`, and `tsupport_subset_closedBall_iff`.
## Main declarations
* `Papers.arxiv_2404_06274.IsSpaceDerivWaveSolOn`,
  `Papers.arxiv_2404_06274.IsSpaceDerivWaveSolOnIcc`,
  `Papers.arxiv_2404_06274.IsTimeDerivWaveSolOn`,
  `Papers.arxiv_2404_06274.IsTimeDerivWaveSolOnIcc`, `.scale`
* `Papers.arxiv_2404_06274.hasDerivAt_abs_rpow`,
  `Papers.arxiv_2404_06274.hasDerivAt_id_mul_abs_rpow`,
  `Papers.arxiv_2404_06274.spaceFlux`, `Papers.arxiv_2404_06274.spaceEnergyPot`,
  `Papers.arxiv_2404_06274.timeEnergyPot`
* `Papers.arxiv_2404_06274.IsSpaceDerivWaveSolOn.eq_zero_of_abs_gt`,
  `Papers.arxiv_2404_06274.IsTimeDerivWaveSolOn.eq_zero_of_abs_gt`,
  `Papers.arxiv_2404_06274.IsSpaceDerivWaveSolOnIcc.eq_zero_of_abs_gt`,
  `Papers.arxiv_2404_06274.IsTimeDerivWaveSolOnIcc.eq_zero_of_abs_gt`
* `Papers.arxiv_2404_06274.spaceDerivWaveBenchmark`,
  `Papers.arxiv_2404_06274.timeDerivWaveBenchmark`,
  `Papers.arxiv_2404_06274.unitBump`, `Papers.arxiv_2404_06274.unitBumpData`,
  `Papers.arxiv_2404_06274.tsupport_subset_closedBall_iff`
## Source correspondence
* `main.tex` (arXiv:2404.06274): `\label{IVP}`,
  `\label{eq:John_t}`, $A = p$ scaling (Sections 3–4), `\label{supp_data}`, and `\label{supp_v}`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2404_06274

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff

/-! ### 1. Classical Solution Predicates and Scaling -/

section SolutionPredicates

/-- $C^2$ solution of $v_{tt} - v_{xx} = A |v_x|^{p-2} v_x v_{xx}$ on $\mathbb{R} \times [0, T)$. -/
def IsSpaceDerivWaveSolOn (p A T : ℝ) (v : ℝ → ℝ → ℝ) (f₀ g₀ : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 (Function.uncurry v) (Set.univ ×ˢ Set.Ico 0 T) ∧
    (∀ t ∈ Set.Ioo 0 T, ∀ x : ℝ,
      deriv (fun s ↦ deriv (v x) s) t - deriv (deriv (fun y ↦ v y t)) x =
        A * |deriv (fun y ↦ v y t) x| ^ (p - 2) * deriv (fun y ↦ v y t) x *
          deriv (deriv (fun y ↦ v y t)) x) ∧
    (∀ x : ℝ, v x 0 = f₀ x) ∧ (∀ x : ℝ, derivWithin (v x) (Set.Ici 0) 0 = g₀ x)

/-- Definitional characterization of `IsSpaceDerivWaveSolOn`. -/
theorem isSpaceDerivWaveSolOn_def (p A T : ℝ) (v : ℝ → ℝ → ℝ) (f₀ g₀ : ℝ → ℝ) :
    IsSpaceDerivWaveSolOn p A T v f₀ g₀ ↔
      ContDiffOn ℝ 2 (Function.uncurry v) (Set.univ ×ˢ Set.Ico 0 T) ∧
        (∀ t ∈ Set.Ioo 0 T, ∀ x : ℝ,
          deriv (fun s ↦ deriv (v x) s) t - deriv (deriv (fun y ↦ v y t)) x =
            A * |deriv (fun y ↦ v y t) x| ^ (p - 2) * deriv (fun y ↦ v y t) x *
              deriv (deriv (fun y ↦ v y t)) x) ∧
        (∀ x : ℝ, v x 0 = f₀ x) ∧ (∀ x : ℝ, derivWithin (v x) (Set.Ici 0) 0 = g₀ x) := Iff.rfl

/-- Regularity projection from `IsSpaceDerivWaveSolOn`. -/
theorem IsSpaceDerivWaveSolOn.contDiffOn {p A T : ℝ} {v : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hv : IsSpaceDerivWaveSolOn p A T v f₀ g₀) :
    ContDiffOn ℝ 2 (Function.uncurry v) (Set.univ ×ˢ Set.Ico 0 T) := hv.1

/-- PDE projection from `IsSpaceDerivWaveSolOn`. -/
theorem IsSpaceDerivWaveSolOn.pde {p A T : ℝ} {v : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hv : IsSpaceDerivWaveSolOn p A T v f₀ g₀) {t : ℝ} (ht : t ∈ Set.Ioo 0 T) (x : ℝ) :
    deriv (fun s ↦ deriv (v x) s) t - deriv (deriv (fun y ↦ v y t)) x =
      A * |deriv (fun y ↦ v y t) x| ^ (p - 2) * deriv (fun y ↦ v y t) x *
        deriv (deriv (fun y ↦ v y t)) x := hv.2.1 t ht x

/-- Initial position projection from `IsSpaceDerivWaveSolOn`. -/
theorem IsSpaceDerivWaveSolOn.initial_pos {p A T : ℝ} {v : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hv : IsSpaceDerivWaveSolOn p A T v f₀ g₀) (x : ℝ) : v x 0 = f₀ x := hv.2.2.1 x

/-- Initial right-hand velocity projection from `IsSpaceDerivWaveSolOn`. -/
theorem IsSpaceDerivWaveSolOn.initial_vel {p A T : ℝ} {v : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hv : IsSpaceDerivWaveSolOn p A T v f₀ g₀) (x : ℝ) : derivWithin (v x) (Set.Ici 0) 0 = g₀ x :=
  hv.2.2.2 x

private lemma deriv_eq_of_Ici {u : ℝ → ℝ} {g : ℝ} (hg : derivWithin u (Set.Ici 0) 0 = g)
    (hd : DifferentiableAt ℝ u 0) : deriv u 0 = g := by
  rw [← (hd.hasDerivAt.hasDerivWithinAt).derivWithin (uniqueDiffWithinAt_Ici 0)]; exact hg

/-- Two-sided time derivative at `0` equals `g₀ x` when `v x` is differentiable at `0`. -/
theorem IsSpaceDerivWaveSolOn.deriv_eq {p A T : ℝ} {v : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hv : IsSpaceDerivWaveSolOn p A T v f₀ g₀) {x : ℝ} (hd : DifferentiableAt ℝ (v x) 0) :
    deriv (v x) 0 = g₀ x := deriv_eq_of_Ici (hv.initial_vel x) hd

/-- Restriction of a space-derivative wave solution to `[0, T')`. -/
theorem IsSpaceDerivWaveSolOn.mono {p A T T' : ℝ} {v : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hv : IsSpaceDerivWaveSolOn p A T v f₀ g₀) (hT : T' ≤ T) :
    IsSpaceDerivWaveSolOn p A T' v f₀ g₀ :=
  ⟨hv.1.mono (Set.prod_mono le_rfl (Set.Ico_subset_Ico_right hT)),
    fun t ht x ↦ hv.2.1 t (Set.Ioo_subset_Ioo_right hT ht) x, hv.2.2.1, hv.2.2.2⟩

private lemma deriv_eq_of_eqOn_Ioi {u₁ u₂ : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (h : ∀ s ∈ Set.Ici (0 : ℝ), u₁ s = u₂ s) :
    deriv u₁ t = deriv u₂ t ∧ deriv (deriv u₁) t = deriv (deriv u₂) t := by
  have h_ev : u₁ =ᶠ[𝓝 t] u₂ := Filter.Eventually.mono (isOpen_Ioi.mem_nhds ht) fun s hs ↦ h s hs.le
  exact ⟨h_ev.deriv_eq,
    EventuallyEq.deriv_eq (h_ev.eventually_nhds.mono fun _ hs ↦ EventuallyEq.deriv_eq hs)⟩

/-- Congruence of `IsSpaceDerivWaveSolOn` under agreement on `ℝ × [0, ∞)` and equal data. -/
theorem IsSpaceDerivWaveSolOn.eq_of_eq {p A T : ℝ} {v w : ℝ → ℝ → ℝ} {f₀ f₁ g₀ g₁ : ℝ → ℝ}
    (hv : IsSpaceDerivWaveSolOn p A T v f₀ g₀) (hvw : ∀ x : ℝ, ∀ t ∈ Set.Ici 0, w x t = v x t)
    (hf : ∀ x : ℝ, f₁ x = f₀ x) (hg : ∀ x : ℝ, g₁ x = g₀ x) :
    IsSpaceDerivWaveSolOn p A T w f₁ g₁ := by
  refine ⟨hv.1.congr fun q hq ↦ hvw q.1 q.2 hq.2.1, fun t ht x ↦ ?_,
    fun x ↦ by rw [hvw x 0 le_rfl, hf x, hv.2.2.1 x],
    fun x ↦ by rw [derivWithin_congr (fun s hs ↦ hvw x s hs) (hvw x 0 le_rfl), hg x, hv.2.2.2 x]⟩
  rw [(deriv_eq_of_eqOn_Ioi ht.1 (hvw x)).2, show (fun y ↦ w y t) = fun y ↦ v y t from
    funext fun y ↦ hvw y t ht.1.le]
  exact hv.2.1 t ht x

/-- $C^2$ solution of $v_{tt} - v_{xx} = A |v_x|^{p-2} v_x v_{xx}$ on $\mathbb{R} \times [0, T]$. -/
def IsSpaceDerivWaveSolOnIcc (p A T : ℝ) (v : ℝ → ℝ → ℝ) (f₀ g₀ : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 (Function.uncurry v) (Set.univ ×ˢ Set.Icc 0 T) ∧
    (∀ t ∈ Set.Ioo 0 T, ∀ x : ℝ,
      deriv (fun s ↦ deriv (v x) s) t - deriv (deriv (fun y ↦ v y t)) x =
        A * |deriv (fun y ↦ v y t) x| ^ (p - 2) * deriv (fun y ↦ v y t) x *
          deriv (deriv (fun y ↦ v y t)) x) ∧
    (∀ x : ℝ, v x 0 = f₀ x) ∧ (∀ x : ℝ, derivWithin (v x) (Set.Ici 0) 0 = g₀ x)

/-- Definitional characterization of `IsSpaceDerivWaveSolOnIcc`. -/
theorem isSpaceDerivWaveSolOnIcc_def (p A T : ℝ) (v : ℝ → ℝ → ℝ) (f₀ g₀ : ℝ → ℝ) :
    IsSpaceDerivWaveSolOnIcc p A T v f₀ g₀ ↔
      ContDiffOn ℝ 2 (Function.uncurry v) (Set.univ ×ˢ Set.Icc 0 T) ∧
        (∀ t ∈ Set.Ioo 0 T, ∀ x : ℝ,
          deriv (fun s ↦ deriv (v x) s) t - deriv (deriv (fun y ↦ v y t)) x =
            A * |deriv (fun y ↦ v y t) x| ^ (p - 2) * deriv (fun y ↦ v y t) x *
              deriv (deriv (fun y ↦ v y t)) x) ∧
        (∀ x : ℝ, v x 0 = f₀ x) ∧ (∀ x : ℝ, derivWithin (v x) (Set.Ici 0) 0 = g₀ x) := Iff.rfl

/-- Regularity projection from `IsSpaceDerivWaveSolOnIcc`. -/
theorem IsSpaceDerivWaveSolOnIcc.contDiffOn {p A T : ℝ} {v : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hv : IsSpaceDerivWaveSolOnIcc p A T v f₀ g₀) :
    ContDiffOn ℝ 2 (Function.uncurry v) (Set.univ ×ˢ Set.Icc 0 T) := hv.1

/-- PDE projection from `IsSpaceDerivWaveSolOnIcc`. -/
theorem IsSpaceDerivWaveSolOnIcc.pde {p A T : ℝ} {v : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hv : IsSpaceDerivWaveSolOnIcc p A T v f₀ g₀) {t : ℝ} (ht : t ∈ Set.Ioo 0 T) (x : ℝ) :
    deriv (fun s ↦ deriv (v x) s) t - deriv (deriv (fun y ↦ v y t)) x =
      A * |deriv (fun y ↦ v y t) x| ^ (p - 2) * deriv (fun y ↦ v y t) x *
        deriv (deriv (fun y ↦ v y t)) x := hv.2.1 t ht x

/-- Initial position projection from `IsSpaceDerivWaveSolOnIcc`. -/
theorem IsSpaceDerivWaveSolOnIcc.initial_pos {p A T : ℝ} {v : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hv : IsSpaceDerivWaveSolOnIcc p A T v f₀ g₀) (x : ℝ) : v x 0 = f₀ x := hv.2.2.1 x

/-- Initial right-hand velocity projection from `IsSpaceDerivWaveSolOnIcc`. -/
theorem IsSpaceDerivWaveSolOnIcc.initial_vel {p A T : ℝ} {v : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hv : IsSpaceDerivWaveSolOnIcc p A T v f₀ g₀) (x : ℝ) :
    derivWithin (v x) (Set.Ici 0) 0 = g₀ x := hv.2.2.2 x

/-- Restrict a closed-interval space-derivative wave solution on `[0, T]` to `[0, T)`. -/
theorem IsSpaceDerivWaveSolOnIcc.to_Ico {p A T : ℝ} {v : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hv : IsSpaceDerivWaveSolOnIcc p A T v f₀ g₀) : IsSpaceDerivWaveSolOn p A T v f₀ g₀ :=
  ⟨hv.1.mono (Set.prod_mono le_rfl Set.Ico_subset_Icc_self), hv.2⟩

/-- Two-sided time derivative at `0` equals `g₀ x` when `v x` is differentiable at `0`. -/
theorem IsSpaceDerivWaveSolOnIcc.deriv_eq {p A T : ℝ} {v : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hv : IsSpaceDerivWaveSolOnIcc p A T v f₀ g₀) {x : ℝ} (hd : DifferentiableAt ℝ (v x) 0) :
    deriv (v x) 0 = g₀ x := hv.to_Ico.deriv_eq hd

/-- Congruence of `IsSpaceDerivWaveSolOnIcc` under agreement on `ℝ × [0, ∞)` and equal data. -/
theorem IsSpaceDerivWaveSolOnIcc.eq_of_eq {p A T : ℝ} {v w : ℝ → ℝ → ℝ} {f₀ f₁ g₀ g₁ : ℝ → ℝ}
    (hv : IsSpaceDerivWaveSolOnIcc p A T v f₀ g₀) (hvw : ∀ x : ℝ, ∀ t ∈ Set.Ici 0, w x t = v x t)
    (hf : ∀ x : ℝ, f₁ x = f₀ x) (hg : ∀ x : ℝ, g₁ x = g₀ x) :
    IsSpaceDerivWaveSolOnIcc p A T w f₁ g₁ :=
  ⟨hv.1.congr fun q hq ↦ hvw q.1 q.2 hq.2.1, (hv.to_Ico.eq_of_eq hvw hf hg).2⟩

/-- $C^2$ solution of $v_{tt} - v_{xx} = A |v_t|^{p-2} v_t v_{tt}$ on $\mathbb{R} \times [0, T)$. -/
def IsTimeDerivWaveSolOn (p A T : ℝ) (v : ℝ → ℝ → ℝ) (f₀ g₀ : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 (Function.uncurry v) (Set.univ ×ˢ Set.Ico 0 T) ∧
    (∀ t ∈ Set.Ioo 0 T, ∀ x : ℝ,
      deriv (fun s ↦ deriv (v x) s) t - deriv (deriv (fun y ↦ v y t)) x =
        A * |deriv (v x) t| ^ (p - 2) * deriv (v x) t * deriv (fun s ↦ deriv (v x) s) t) ∧
    (∀ x : ℝ, v x 0 = f₀ x) ∧ (∀ x : ℝ, derivWithin (v x) (Set.Ici 0) 0 = g₀ x)

/-- Definitional characterization of `IsTimeDerivWaveSolOn`. -/
theorem isTimeDerivWaveSolOn_def (p A T : ℝ) (v : ℝ → ℝ → ℝ) (f₀ g₀ : ℝ → ℝ) :
    IsTimeDerivWaveSolOn p A T v f₀ g₀ ↔
      ContDiffOn ℝ 2 (Function.uncurry v) (Set.univ ×ˢ Set.Ico 0 T) ∧
        (∀ t ∈ Set.Ioo 0 T, ∀ x : ℝ,
          deriv (fun s ↦ deriv (v x) s) t - deriv (deriv (fun y ↦ v y t)) x =
            A * |deriv (v x) t| ^ (p - 2) * deriv (v x) t * deriv (fun s ↦ deriv (v x) s) t) ∧
        (∀ x : ℝ, v x 0 = f₀ x) ∧ (∀ x : ℝ, derivWithin (v x) (Set.Ici 0) 0 = g₀ x) := Iff.rfl

/-- Regularity projection from `IsTimeDerivWaveSolOn`. -/
theorem IsTimeDerivWaveSolOn.contDiffOn {p A T : ℝ} {v : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hv : IsTimeDerivWaveSolOn p A T v f₀ g₀) :
    ContDiffOn ℝ 2 (Function.uncurry v) (Set.univ ×ˢ Set.Ico 0 T) := hv.1

/-- PDE projection from `IsTimeDerivWaveSolOn`. -/
theorem IsTimeDerivWaveSolOn.pde {p A T : ℝ} {v : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hv : IsTimeDerivWaveSolOn p A T v f₀ g₀) {t : ℝ} (ht : t ∈ Set.Ioo 0 T) (x : ℝ) :
    deriv (fun s ↦ deriv (v x) s) t - deriv (deriv (fun y ↦ v y t)) x =
      A * |deriv (v x) t| ^ (p - 2) * deriv (v x) t * deriv (fun s ↦ deriv (v x) s) t :=
  hv.2.1 t ht x

/-- Initial position projection from `IsTimeDerivWaveSolOn`. -/
theorem IsTimeDerivWaveSolOn.initial_pos {p A T : ℝ} {v : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hv : IsTimeDerivWaveSolOn p A T v f₀ g₀) (x : ℝ) : v x 0 = f₀ x := hv.2.2.1 x

/-- Initial right-hand velocity projection from `IsTimeDerivWaveSolOn`. -/
theorem IsTimeDerivWaveSolOn.initial_vel {p A T : ℝ} {v : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hv : IsTimeDerivWaveSolOn p A T v f₀ g₀) (x : ℝ) : derivWithin (v x) (Set.Ici 0) 0 = g₀ x :=
  hv.2.2.2 x

/-- Two-sided time derivative at `0` equals `g₀ x` when `v x` is differentiable at `0`. -/
theorem IsTimeDerivWaveSolOn.deriv_eq {p A T : ℝ} {v : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hv : IsTimeDerivWaveSolOn p A T v f₀ g₀) {x : ℝ} (hd : DifferentiableAt ℝ (v x) 0) :
    deriv (v x) 0 = g₀ x := deriv_eq_of_Ici (hv.initial_vel x) hd

/-- Restriction of a time-derivative wave solution to `[0, T')`. -/
theorem IsTimeDerivWaveSolOn.mono {p A T T' : ℝ} {v : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hv : IsTimeDerivWaveSolOn p A T v f₀ g₀) (hT : T' ≤ T) : IsTimeDerivWaveSolOn p A T' v f₀ g₀ :=
  ⟨hv.1.mono (Set.prod_mono le_rfl (Set.Ico_subset_Ico_right hT)),
    fun t ht x ↦ hv.2.1 t (Set.Ioo_subset_Ioo_right hT ht) x, hv.2.2.1, hv.2.2.2⟩

/-- Congruence of `IsTimeDerivWaveSolOn` under agreement on `ℝ × [0, ∞)` and equal data. -/
theorem IsTimeDerivWaveSolOn.eq_of_eq {p A T : ℝ} {v w : ℝ → ℝ → ℝ} {f₀ f₁ g₀ g₁ : ℝ → ℝ}
    (hv : IsTimeDerivWaveSolOn p A T v f₀ g₀) (hvw : ∀ x : ℝ, ∀ t ∈ Set.Ici 0, w x t = v x t)
    (hf : ∀ x : ℝ, f₁ x = f₀ x) (hg : ∀ x : ℝ, g₁ x = g₀ x) :
    IsTimeDerivWaveSolOn p A T w f₁ g₁ := by
  refine ⟨hv.1.congr fun q hq ↦ hvw q.1 q.2 hq.2.1, fun t ht x ↦ ?_,
    fun x ↦ by rw [hvw x 0 le_rfl, hf x, hv.2.2.1 x],
    fun x ↦ by rw [derivWithin_congr (fun s hs ↦ hvw x s hs) (hvw x 0 le_rfl), hg x, hv.2.2.2 x]⟩
  have h_dt := deriv_eq_of_eqOn_Ioi ht.1 (hvw x)
  rw [h_dt.1, h_dt.2, show (fun y ↦ w y t) = fun y ↦ v y t from funext fun y ↦ hvw y t ht.1.le]
  exact hv.2.1 t ht x

/-- $C^2$ solution of $v_{tt} - v_{xx} = A |v_t|^{p-2} v_t v_{tt}$ on $\mathbb{R} \times [0, T]$. -/
def IsTimeDerivWaveSolOnIcc (p A T : ℝ) (v : ℝ → ℝ → ℝ) (f₀ g₀ : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 (Function.uncurry v) (Set.univ ×ˢ Set.Icc 0 T) ∧
    (∀ t ∈ Set.Ioo 0 T, ∀ x : ℝ,
      deriv (fun s ↦ deriv (v x) s) t - deriv (deriv (fun y ↦ v y t)) x =
        A * |deriv (v x) t| ^ (p - 2) * deriv (v x) t * deriv (fun s ↦ deriv (v x) s) t) ∧
    (∀ x : ℝ, v x 0 = f₀ x) ∧ (∀ x : ℝ, derivWithin (v x) (Set.Ici 0) 0 = g₀ x)

/-- Definitional characterization of `IsTimeDerivWaveSolOnIcc`. -/
theorem isTimeDerivWaveSolOnIcc_def (p A T : ℝ) (v : ℝ → ℝ → ℝ) (f₀ g₀ : ℝ → ℝ) :
    IsTimeDerivWaveSolOnIcc p A T v f₀ g₀ ↔
      ContDiffOn ℝ 2 (Function.uncurry v) (Set.univ ×ˢ Set.Icc 0 T) ∧
        (∀ t ∈ Set.Ioo 0 T, ∀ x : ℝ,
          deriv (fun s ↦ deriv (v x) s) t - deriv (deriv (fun y ↦ v y t)) x =
            A * |deriv (v x) t| ^ (p - 2) * deriv (v x) t * deriv (fun s ↦ deriv (v x) s) t) ∧
        (∀ x : ℝ, v x 0 = f₀ x) ∧ (∀ x : ℝ, derivWithin (v x) (Set.Ici 0) 0 = g₀ x) := Iff.rfl

/-- Regularity projection from `IsTimeDerivWaveSolOnIcc`. -/
theorem IsTimeDerivWaveSolOnIcc.contDiffOn {p A T : ℝ} {v : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hv : IsTimeDerivWaveSolOnIcc p A T v f₀ g₀) :
    ContDiffOn ℝ 2 (Function.uncurry v) (Set.univ ×ˢ Set.Icc 0 T) := hv.1

/-- PDE projection from `IsTimeDerivWaveSolOnIcc`. -/
theorem IsTimeDerivWaveSolOnIcc.pde {p A T : ℝ} {v : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hv : IsTimeDerivWaveSolOnIcc p A T v f₀ g₀) {t : ℝ} (ht : t ∈ Set.Ioo 0 T) (x : ℝ) :
    deriv (fun s ↦ deriv (v x) s) t - deriv (deriv (fun y ↦ v y t)) x =
      A * |deriv (v x) t| ^ (p - 2) * deriv (v x) t * deriv (fun s ↦ deriv (v x) s) t :=
  hv.2.1 t ht x

/-- Initial position projection from `IsTimeDerivWaveSolOnIcc`. -/
theorem IsTimeDerivWaveSolOnIcc.initial_pos {p A T : ℝ} {v : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hv : IsTimeDerivWaveSolOnIcc p A T v f₀ g₀) (x : ℝ) : v x 0 = f₀ x := hv.2.2.1 x

/-- Initial right-hand velocity projection from `IsTimeDerivWaveSolOnIcc`. -/
theorem IsTimeDerivWaveSolOnIcc.initial_vel {p A T : ℝ} {v : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hv : IsTimeDerivWaveSolOnIcc p A T v f₀ g₀) (x : ℝ) :
    derivWithin (v x) (Set.Ici 0) 0 = g₀ x := hv.2.2.2 x

/-- Restrict a closed-interval time-derivative wave solution on `[0, T]` to `[0, T)`. -/
theorem IsTimeDerivWaveSolOnIcc.to_Ico {p A T : ℝ} {v : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hv : IsTimeDerivWaveSolOnIcc p A T v f₀ g₀) : IsTimeDerivWaveSolOn p A T v f₀ g₀ :=
  ⟨hv.1.mono (Set.prod_mono le_rfl Set.Ico_subset_Icc_self), hv.2⟩

/-- Two-sided time derivative at `0` equals `g₀ x` when `v x` is differentiable at `0`. -/
theorem IsTimeDerivWaveSolOnIcc.deriv_eq {p A T : ℝ} {v : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hv : IsTimeDerivWaveSolOnIcc p A T v f₀ g₀) {x : ℝ} (hd : DifferentiableAt ℝ (v x) 0) :
    deriv (v x) 0 = g₀ x := hv.to_Ico.deriv_eq hd

/-- Congruence of `IsTimeDerivWaveSolOnIcc` under agreement on `ℝ × [0, ∞)` and equal data. -/
theorem IsTimeDerivWaveSolOnIcc.eq_of_eq {p A T : ℝ} {v w : ℝ → ℝ → ℝ} {f₀ f₁ g₀ g₁ : ℝ → ℝ}
    (hv : IsTimeDerivWaveSolOnIcc p A T v f₀ g₀) (hvw : ∀ x : ℝ, ∀ t ∈ Set.Ici 0, w x t = v x t)
    (hf : ∀ x : ℝ, f₁ x = f₀ x) (hg : ∀ x : ℝ, g₁ x = g₀ x) :
    IsTimeDerivWaveSolOnIcc p A T w f₁ g₁ :=
  ⟨hv.1.congr fun q hq ↦ hvw q.1 q.2 hq.2.1, (hv.to_Ico.eq_of_eq hvw hf hg).2⟩

/-- Scaling identity `|α * r| ^ (p - 2) * (α * r) = α ^ (p - 1) * |r| ^ (p - 2) * r` valid for
every `r : ℝ` (including `r = 0`) and `0 < α`. -/
theorem abs_rpow_sub_two_mul_const_mul {α p : ℝ} (hα : 0 < α) (r : ℝ) :
    |α * r| ^ (p - 2) * (α * r) = α ^ (p - 1) * |r| ^ (p - 2) * r := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · rw [abs_mul, abs_of_pos hα, Real.mul_rpow hα.le (abs_nonneg r)]
    have hα_exp : α ^ (p - 2) * α = α ^ (p - 1) := by
      have h := (Real.rpow_add hα (p - 2) 1).symm; rw [Real.rpow_one] at h; convert h using 2; ring
    calc α ^ (p - 2) * |r| ^ (p - 2) * (α * r)
        = (α ^ (p - 2) * α) * |r| ^ (p - 2) * r := by ring
      _ = α ^ (p - 1) * |r| ^ (p - 2) * r := by rw [hα_exp]

private lemma deriv_const_mul_space_two (α : ℝ) (v : ℝ → ℝ → ℝ) (x t : ℝ) :
    deriv (deriv (fun y ↦ α * v y t)) x = α * deriv (deriv (fun y ↦ v y t)) x := by
  rw [show (deriv fun y ↦ α * v y t) = fun y ↦ α * deriv (fun z ↦ v z t) y from
    funext fun y ↦ deriv_const_mul_field (u := α), deriv_const_mul_field]

private lemma deriv_const_mul_time_two (α : ℝ) (v : ℝ → ℝ → ℝ) (x t : ℝ) :
    deriv (fun s ↦ deriv (fun τ ↦ α * v x τ) s) t = α * deriv (fun s ↦ deriv (v x) s) t := by
  rw [show (fun s ↦ deriv (fun τ ↦ α * v x τ) s) = fun s ↦ α * deriv (v x) s from
    funext fun s ↦ deriv_const_mul_field (u := α), deriv_const_mul_field]

private lemma scaling_factor_pow {p A : ℝ} (hp : 1 < p) (hA : 0 < A) :
    0 < (A / p) ^ (1 / (p - 1)) ∧ p * ((A / p) ^ (1 / (p - 1))) ^ (p - 1) = A := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  refine ⟨Real.rpow_pos_of_pos (div_pos hA hp_pos) _, ?_⟩
  rw [← Real.rpow_mul (div_pos hA hp_pos).le, one_div_mul_cancel (sub_ne_zero.mpr hp.ne'),
    Real.rpow_one]
  field_simp [hp_pos.ne']

/-- Scaling reduction to `A = p` for `IsSpaceDerivWaveSolOn`: for `1 < p` and `0 < A`, multiplying
a solution by `α = (A / p) ^ (1 / (p - 1))` produces a solution with coefficient `p`. -/
theorem IsSpaceDerivWaveSolOn.scale {p A T : ℝ} {v : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hp : 1 < p) (hA : 0 < A) (hv : IsSpaceDerivWaveSolOn p A T v f₀ g₀) :
    IsSpaceDerivWaveSolOn p p T
      (fun x t ↦ (A / p) ^ (1 / (p - 1)) * v x t)
      (fun x ↦ (A / p) ^ (1 / (p - 1)) * f₀ x) (fun x ↦ (A / p) ^ (1 / (p - 1)) * g₀ x) := by
  set α : ℝ := (A / p) ^ (1 / (p - 1))
  obtain ⟨hα_pos, hα_pow⟩ := scaling_factor_pow hp hA
  refine ⟨contDiffOn_const.mul hv.1, fun t ht x ↦ ?_, fun x ↦ by dsimp only; rw [hv.2.2.1 x],
    fun x ↦ by dsimp only; rw [derivWithin_const_mul_field, hv.2.2.2 x]⟩
  dsimp only
  rw [deriv_const_mul_time_two, deriv_const_mul_space_two,
    show deriv (fun y ↦ α * v y t) x = α * deriv (fun y ↦ v y t) x from
      deriv_const_mul_field (u := α), mul_assoc p, abs_rpow_sub_two_mul_const_mul hα_pos]
  calc α * deriv (fun s ↦ deriv (v x) s) t - α * deriv (deriv (fun y ↦ v y t)) x
      = α * (deriv (fun s ↦ deriv (v x) s) t - deriv (deriv (fun y ↦ v y t)) x) := by ring
    _ = p * (α ^ (p - 1) * |deriv (fun y ↦ v y t) x| ^ (p - 2) * deriv (fun y ↦ v y t) x) *
          (α * deriv (deriv (fun y ↦ v y t)) x) := by rw [hv.2.1 t ht x, ← hα_pow]; ring

/-- Scaled initial-data specialization of `IsSpaceDerivWaveSolOn.scale` for `(ε * f, ε * g)`. -/
theorem IsSpaceDerivWaveSolOn.scale_eps {p A T ε : ℝ} {v : ℝ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hp : 1 < p) (hA : 0 < A)
    (hv : IsSpaceDerivWaveSolOn p A T v (fun x ↦ ε * f x) (fun x ↦ ε * g x)) :
    IsSpaceDerivWaveSolOn p p T (fun x t ↦ (A / p) ^ (1 / (p - 1)) * v x t)
      (fun x ↦ (A / p) ^ (1 / (p - 1)) * ε * f x) (fun x ↦ (A / p) ^ (1 / (p - 1)) * ε * g x) :=
  (hv.scale hp hA).eq_of_eq (fun _ _ _ ↦ rfl) (fun _ ↦ by ring) (fun _ ↦ by ring)

/-- Scaling reduction to `A = p` for `IsTimeDerivWaveSolOn`: for `1 < p` and `0 < A`, multiplying
a solution by `α = (A / p) ^ (1 / (p - 1))` produces a solution with coefficient `p`. -/
theorem IsTimeDerivWaveSolOn.scale {p A T : ℝ} {v : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hp : 1 < p) (hA : 0 < A) (hv : IsTimeDerivWaveSolOn p A T v f₀ g₀) :
    IsTimeDerivWaveSolOn p p T
      (fun x t ↦ (A / p) ^ (1 / (p - 1)) * v x t)
      (fun x ↦ (A / p) ^ (1 / (p - 1)) * f₀ x) (fun x ↦ (A / p) ^ (1 / (p - 1)) * g₀ x) := by
  set α : ℝ := (A / p) ^ (1 / (p - 1))
  obtain ⟨hα_pos, hα_pow⟩ := scaling_factor_pow hp hA
  refine ⟨contDiffOn_const.mul hv.1, fun t ht x ↦ ?_, fun x ↦ by dsimp only; rw [hv.2.2.1 x],
    fun x ↦ by dsimp only; rw [derivWithin_const_mul_field, hv.2.2.2 x]⟩
  dsimp only
  rw [deriv_const_mul_time_two, deriv_const_mul_space_two,
    show deriv (fun s ↦ α * v x s) t = α * deriv (v x) t from deriv_const_mul_field (u := α),
    mul_assoc p, abs_rpow_sub_two_mul_const_mul hα_pos]
  calc α * deriv (fun s ↦ deriv (v x) s) t - α * deriv (deriv (fun y ↦ v y t)) x
      = α * (deriv (fun s ↦ deriv (v x) s) t - deriv (deriv (fun y ↦ v y t)) x) := by ring
    _ = p * (α ^ (p - 1) * |deriv (v x) t| ^ (p - 2) * deriv (v x) t) *
          (α * deriv (fun s ↦ deriv (v x) s) t) := by rw [hv.2.1 t ht x, ← hα_pow]; ring

/-- Scaled initial-data specialization of `IsTimeDerivWaveSolOn.scale` for `(ε * f, ε * g)`. -/
theorem IsTimeDerivWaveSolOn.scale_eps {p A T ε : ℝ} {v : ℝ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hp : 1 < p) (hA : 0 < A)
    (hv : IsTimeDerivWaveSolOn p A T v (fun x ↦ ε * f x) (fun x ↦ ε * g x)) :
    IsTimeDerivWaveSolOn p p T (fun x t ↦ (A / p) ^ (1 / (p - 1)) * v x t)
      (fun x ↦ (A / p) ^ (1 / (p - 1)) * ε * f x) (fun x ↦ (A / p) ^ (1 / (p - 1)) * ε * g x) :=
  (hv.scale hp hA).eq_of_eq (fun _ _ _ ↦ rfl) (fun _ ↦ by ring) (fun _ ↦ by ring)

end SolutionPredicates

/-! ### 2. Exact Quasilinear Energy Fluxes and Power Derivatives -/

section EnergyFluxes

/-- For any `p > 1`, `r ↦ |r| ^ p` is differentiable at every `r : ℝ` (including `r = 0` and
`1 < p < 2`) with derivative `p * |r| ^ (p - 2) * r`. -/
theorem hasDerivAt_abs_rpow {p : ℝ} (hp : 1 < p) (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ |x| ^ p) (p * |r| ^ (p - 2) * r) r := by
  rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
  · have hev : (fun x : ℝ ↦ |x| ^ p) =ᶠ[𝓝 r] fun x ↦ (-x) ^ p :=
      Filter.Eventually.mono (Iio_mem_nhds hr_neg) fun _ hx ↦ by dsimp only; rw [abs_of_neg hx]
    have hd : HasDerivAt (fun x : ℝ ↦ (-x) ^ p) (p * (-r) ^ (p - 1) * (-1)) r :=
      (Real.hasDerivAt_rpow_const (Or.inl (neg_ne_zero.mpr hr_neg.ne))).comp r (hasDerivAt_neg r)
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    have hexp : (-r) ^ (p - 2) * (-r) = (-r) ^ (p - 1) := by
      have h := (Real.rpow_add (neg_pos.mpr hr_neg) (p - 2) 1).symm
      rw [Real.rpow_one] at h; convert h using 2; ring
    rw [abs_of_neg hr_neg, ← hexp]; ring
  · rw [abs_zero, mul_zero, hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    have hp1 : 0 < p - 1 := sub_pos.mpr hp
    have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
    have hlim : Tendsto (fun h : ℝ ↦ |h| ^ (p - 1)) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow hp1.ne'] using
        ((continuous_abs.rpow_const fun _ ↦ Or.inr hp1.le).continuousAt (x := (0 : ℝ))).tendsto
    filter_upwards [hlim.eventually (Iio_mem_nhds hc)] with h hh
    simp only [smul_eq_mul, mul_zero, Real.norm_eq_abs, abs_zero, Real.zero_rpow hp0, sub_zero]
    rcases eq_or_ne h 0 with rfl | hh_ne
    · simp [Real.zero_rpow hp0]
    · have hpow : |h| ^ p = |h| ^ (p - 1) * |h| := by
        have h1 := Real.rpow_add (abs_pos.mpr hh_ne) (p - 1) 1
        rwa [Real.rpow_one, sub_add_cancel] at h1
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg h) p), hpow]
      exact mul_le_mul_of_nonneg_right hh.le (abs_nonneg h)
  · have hev : (fun x : ℝ ↦ |x| ^ p) =ᶠ[𝓝 r] fun x ↦ x ^ p :=
      Filter.Eventually.mono (Ioi_mem_nhds hr_pos) fun _ hx ↦ by dsimp only; rw [abs_of_pos hx]
    have hd : HasDerivAt (fun x : ℝ ↦ x ^ p) (p * r ^ (p - 1)) r :=
      Real.hasDerivAt_rpow_const (Or.inl hr_pos.ne')
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    have hexp : r ^ (p - 2) * r = r ^ (p - 1) := by
      have h := (Real.rpow_add hr_pos (p - 2) 1).symm
      rw [Real.rpow_one] at h; convert h using 2; ring
    rw [abs_of_pos hr_pos, mul_assoc, hexp]

/-- For any `p > 1`, `r ↦ r * |r| ^ p` is differentiable at every `r : ℝ` with derivative
`(p + 1) * |r| ^ p`. -/
theorem hasDerivAt_id_mul_abs_rpow {p : ℝ} (hp : 1 < p) (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x * |x| ^ p) ((p + 1) * |r| ^ p) r := by
  refine ((hasDerivAt_id r).mul (hasDerivAt_abs_rpow hp r)).congr_deriv ?_
  rcases eq_or_ne r 0 with rfl | hr
  · simp [Real.zero_rpow (zero_lt_one.trans hp).ne']
  · have hr2 : r * r = |r| ^ (2 : ℝ) := by rw [← sq, ← sq_abs r, Real.rpow_two]
    have hexp : |r| ^ (p - 2) * |r| ^ (2 : ℝ) = |r| ^ p := by
      have h := (Real.rpow_add (abs_pos.mpr hr) (p - 2) 2).symm; convert h using 2; ring
    calc 1 * |r| ^ p + r * (p * |r| ^ (p - 2) * r)
        = |r| ^ p + p * (|r| ^ (p - 2) * (r * r)) := by ring
      _ = (p + 1) * |r| ^ p := by rw [hr2, hexp]; ring

private lemma hasDerivAt_half_sq (r : ℝ) : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) r r := by
  simpa using (hasDerivAt_pow 2 r).div_const 2

/-- Nonlinear spatial flux `r + (A / p) * |r| ^ p`. -/
def spaceFlux (A p r : ℝ) : ℝ := r + (A / p) * |r| ^ p

/-- Definitional unfolding of `spaceFlux`. -/
theorem spaceFlux_def (A p r : ℝ) : spaceFlux A p r = r + (A / p) * |r| ^ p := rfl

/-- Evaluation formula for `spaceFlux`. -/
@[simp, grind =]
theorem spaceFlux_apply (A p r : ℝ) : spaceFlux A p r = r + (A / p) * |r| ^ p := rfl

/-- `spaceFlux` vanishes at `0` whenever `p ≠ 0`. -/
theorem spaceFlux_zero (A : ℝ) {p : ℝ} (hp : p ≠ 0) : spaceFlux A p 0 = 0 := by
  simp [Real.zero_rpow hp]

/-- Nonlinear spatial potential `r ^ 2 / 2 + (A / (p * (p + 1))) * (r * |r| ^ p)`. -/
def spaceEnergyPot (A p r : ℝ) : ℝ := r ^ 2 / 2 + (A / (p * (p + 1))) * (r * |r| ^ p)

/-- Definitional unfolding of `spaceEnergyPot`. -/
theorem spaceEnergyPot_def (A p r : ℝ) :
    spaceEnergyPot A p r = r ^ 2 / 2 + (A / (p * (p + 1))) * (r * |r| ^ p) := rfl

/-- Evaluation formula for `spaceEnergyPot`. -/
@[simp, grind =] theorem spaceEnergyPot_apply (A p r : ℝ) :
    spaceEnergyPot A p r = r ^ 2 / 2 + (A / (p * (p + 1))) * (r * |r| ^ p) := rfl

/-- `spaceEnergyPot` vanishes at `0`. -/
theorem spaceEnergyPot_zero (A p : ℝ) : spaceEnergyPot A p 0 = 0 := by simp

/-- For `p > 1`, `spaceFlux A p` has derivative `1 + A * |r| ^ (p - 2) * r` at every `r : ℝ`. -/
theorem hasDerivAt_spaceFlux {A p : ℝ} (hp : 1 < p) (r : ℝ) :
    HasDerivAt (spaceFlux A p) (1 + A * |r| ^ (p - 2) * r) r := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hd := (hasDerivAt_id r).add ((hasDerivAt_abs_rpow hp r).const_mul (A / p))
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall
    fun _ ↦ (spaceFlux_def A p _).symm)).congr_deriv ?_
  field_simp [hp0]

/-- For `p > 1`, `spaceEnergyPot A p` has derivative `spaceFlux A p r` at every `r : ℝ`. -/
theorem hasDerivAt_spaceEnergyPot {A p : ℝ} (hp : 1 < p) (r : ℝ) :
    HasDerivAt (spaceEnergyPot A p) (spaceFlux A p r) r := by
  have hp1 : p + 1 ≠ 0 := by linarith
  refine (((hasDerivAt_half_sq r).add ((hasDerivAt_id_mul_abs_rpow hp r).const_mul
    (A / (p * (p + 1))))).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ (spaceEnergyPot_def A p _).symm)).congr_deriv ?_
  rw [spaceFlux_def]; field_simp [hp1]

/-- Nonlinear temporal energy potential `s ^ 2 / 2 - (A / (p + 1)) * (s * |s| ^ p)`. -/
def timeEnergyPot (A p s : ℝ) : ℝ := s ^ 2 / 2 - (A / (p + 1)) * (s * |s| ^ p)

/-- Definitional unfolding of `timeEnergyPot`. -/
theorem timeEnergyPot_def (A p s : ℝ) :
    timeEnergyPot A p s = s ^ 2 / 2 - (A / (p + 1)) * (s * |s| ^ p) := rfl

/-- Evaluation formula for `timeEnergyPot`. -/
@[simp, grind =] theorem timeEnergyPot_apply (A p s : ℝ) :
    timeEnergyPot A p s = s ^ 2 / 2 - (A / (p + 1)) * (s * |s| ^ p) := rfl

/-- `timeEnergyPot` vanishes at `0`. -/
theorem timeEnergyPot_zero (A p : ℝ) : timeEnergyPot A p 0 = 0 := by simp

/-- For `p > 1`, `timeEnergyPot A p` has derivative `s - A * |s| ^ p` at every `s : ℝ`. -/
theorem hasDerivAt_timeEnergyPot {A p : ℝ} (hp : 1 < p) (s : ℝ) :
    HasDerivAt (timeEnergyPot A p) (s - A * |s| ^ p) s := by
  have hp1 : p + 1 ≠ 0 := by linarith
  refine (((hasDerivAt_half_sq s).sub ((hasDerivAt_id_mul_abs_rpow hp s).const_mul
    (A / (p + 1)))).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ (timeEnergyPot_def A p _).symm)).congr_deriv ?_
  field_simp [hp1]

/-- Identity `s - A * |s| ^ p = (1 - A * |s| ^ (p - 2) * s) * s` for all `s : ℝ` when `0 < p`. -/
theorem sub_mul_abs_rpow_eq (A : ℝ) {p : ℝ} (hp : 0 < p) (s : ℝ) :
    s - A * |s| ^ p = (1 - A * |s| ^ (p - 2) * s) * s := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [Real.zero_rpow hp.ne']
  · have hs2 : s * s = |s| ^ (2 : ℝ) := by rw [← sq, ← sq_abs s, Real.rpow_two]
    have hexp : |s| ^ (p - 2) * |s| ^ (2 : ℝ) = |s| ^ p := by
      have h := (Real.rpow_add (abs_pos.mpr hs) (p - 2) 2).symm; convert h using 2; ring
    calc s - A * |s| ^ p = s - A * (|s| ^ (p - 2) * (s * s)) := by rw [hs2, hexp]
      _ = (1 - A * |s| ^ (p - 2) * s) * s := by ring

end EnergyFluxes

/-! ### 3. Shared Backward-Cone Energy Bootstrapping and Finite Propagation Speed -/

section FinitePropagationSpeed

private noncomputable def vxWithin (v : ℝ → ℝ → ℝ) (T x t : ℝ) : ℝ :=
  fderivWithin ℝ (Function.uncurry v) (Set.univ ×ˢ Set.Ico 0 T) (x, t) (1, 0)

private noncomputable def vtWithin (v : ℝ → ℝ → ℝ) (T x t : ℝ) : ℝ :=
  fderivWithin ℝ (Function.uncurry v) (Set.univ ×ˢ Set.Ico 0 T) (x, t) (0, 1)

private noncomputable def vxxAt (v : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  fderiv ℝ (fderiv ℝ (Function.uncurry v)) (x, t) (1, 0) (1, 0)

private noncomputable def vttAt (v : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  fderiv ℝ (fderiv ℝ (Function.uncurry v)) (x, t) (0, 1) (0, 1)

private noncomputable def vxtAt (v : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  fderiv ℝ (fderiv ℝ (Function.uncurry v)) (x, t) (0, 1) (1, 0)

private lemma continuousOn_vxWithin_vtWithin {v : ℝ → ℝ → ℝ} {T : ℝ}
    (hv : ContDiffOn ℝ 2 (Function.uncurry v) (Set.univ ×ˢ Set.Ico 0 T)) :
    ContinuousOn (Function.uncurry (vxWithin v T)) (Set.univ ×ˢ Set.Ico 0 T) ∧
      ContinuousOn (Function.uncurry (vtWithin v T)) (Set.univ ×ˢ Set.Ico 0 T) := by
  have hf := hv.continuousOn_fderivWithin
    ((uniqueDiffOn_univ (E := ℝ)).prod (uniqueDiffOn_Ico 0 T)) (by norm_num)
  exact ⟨hf.clm_apply (continuousOn_const (c := ((1 : ℝ), (0 : ℝ)))),
    hf.clm_apply (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))⟩

private lemma hasDerivAt_vxWithin_vtWithin_slice {v : ℝ → ℝ → ℝ} {T : ℝ}
    (hv : ContDiffOn ℝ 2 (Function.uncurry v) (Set.univ ×ˢ Set.Ico 0 T))
    {x t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    HasDerivAt (fun y ↦ v y t) (vxWithin v T x t) x ∧
      HasDerivWithinAt (v x) (vtWithin v T x t) (Set.Ico 0 T) t := by
  have hdiff : HasFDerivWithinAt (Function.uncurry v)
      (fderivWithin ℝ (Function.uncurry v) (Set.univ ×ˢ Set.Ico 0 T) (x, t))
      (Set.univ ×ˢ Set.Ico 0 T) (x, t) :=
    ((hv.contDiffWithinAt ⟨trivial, ht⟩).differentiableWithinAt (by norm_num)).hasFDerivWithinAt
  have hx : HasDerivAt (fun y ↦ v y t) (vxWithin v T x t) x :=
    hasDerivWithinAt_univ.mp <| by
      simpa [vxWithin, Function.comp_def] using
        hdiff.comp_hasDerivWithinAt x (TauCeti.hasDerivAt_prodMk_left x t).hasDerivWithinAt
          (show MapsTo (fun y : ℝ ↦ (y, t)) univ (Set.univ ×ˢ Set.Ico 0 T) from
            fun _ _ ↦ ⟨trivial, ht⟩)
  have ht_d : HasDerivWithinAt (v x) (vtWithin v T x t) (Set.Ico 0 T) t := by
    simpa [vtWithin, Function.comp_def] using
      hdiff.comp_hasDerivWithinAt t (TauCeti.hasDerivAt_prodMk_right x t).hasDerivWithinAt
        (show MapsTo (fun s : ℝ ↦ (x, s)) (Set.Ico 0 T) (Set.univ ×ˢ Set.Ico 0 T) from
          fun _ hs ↦ ⟨trivial, hs⟩)
  exact ⟨hx, ht_d⟩

private lemma vtWithin_zero_eq {v : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hv : ContDiffOn ℝ 2 (Function.uncurry v) (Set.univ ×ˢ Set.Ico 0 T)) (x : ℝ) :
    vtWithin v T x 0 = derivWithin (v x) (Set.Ici 0) 0 := by
  have hdt := (hasDerivAt_vxWithin_vtWithin_slice hv (x := x) ⟨le_rfl, hT⟩).2
  have hmem : Set.Ico 0 T ∈ 𝓝[Set.Ici 0] 0 :=
    mem_nhdsWithin.mpr ⟨Set.Iio T, isOpen_Iio, hT, fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩
  exact ((hdt.mono_of_mem_nhdsWithin hmem).derivWithin (uniqueDiffWithinAt_Ici 0)).symm

private lemma open_strip_derivs {v : ℝ → ℝ → ℝ} {T : ℝ}
    (hv : ContDiffOn ℝ 2 (Function.uncurry v) (Set.univ ×ˢ Set.Ico 0 T)) :
    (∀ x : ℝ, ∀ t ∈ Set.Ioo 0 T,
      vxWithin v T x t = deriv (fun y ↦ v y t) x ∧ vtWithin v T x t = deriv (v x) t ∧
        HasDerivAt (fun y ↦ vxWithin v T y t) (vxxAt v x t) x ∧
        HasDerivAt (fun s ↦ vxWithin v T x s) (vxtAt v x t) t ∧
        HasDerivAt (fun y ↦ vtWithin v T y t) (vxtAt v x t) x ∧
        HasDerivAt (fun s ↦ vtWithin v T x s) (vttAt v x t) t ∧
        vxxAt v x t = deriv (deriv (fun y ↦ v y t)) x ∧
        vttAt v x t = deriv (fun s ↦ deriv (v x) s) t) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ vxxAt v p.1 p.2) (Set.univ ×ˢ Set.Ioo 0 T) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ vttAt v p.1 p.2) (Set.univ ×ˢ Set.Ioo 0 T) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ vxtAt v p.1 p.2) (Set.univ ×ˢ Set.Ioo 0 T) := by
  have hU : IsOpen ((Set.univ : Set ℝ) ×ˢ Set.Ioo 0 T) := (isOpen_univ (X := ℝ)).prod isOpen_Ioo
  have hvU : ContDiffOn ℝ 2 (Function.uncurry v) (Set.univ ×ˢ Set.Ioo 0 T) :=
    hv.mono (Set.prod_mono le_rfl Set.Ioo_subset_Ico_self)
  have hL : ContDiffOn ℝ 1 (fderiv ℝ (Function.uncurry v)) (Set.univ ×ˢ Set.Ioo 0 T) :=
    hvU.fderiv_of_isOpen hU (by norm_num)
  have hL2 := hL.continuousOn_fderiv_of_isOpen hU le_rfl
  refine ⟨fun x t ht ↦ ?_,
    (hL2.clm_apply (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))).clm_apply
      (continuousOn_const (c := ((1 : ℝ), (0 : ℝ)))),
    (hL2.clm_apply (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))).clm_apply
      (continuousOn_const (c := ((0 : ℝ), (1 : ℝ)))),
    (hL2.clm_apply (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))).clm_apply
      (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))⟩
  have hU_at : ∀ y : ℝ, ∀ s ∈ Set.Ioo 0 T, ContDiffAt ℝ 2 (Function.uncurry v) (y, s) :=
    fun y s hs ↦ hvU.contDiffAt (hU.mem_nhds ⟨trivial, hs⟩)
  have hf_eq : ∀ y : ℝ, ∀ s ∈ Set.Ioo 0 T,
      fderivWithin ℝ (Function.uncurry v) (Set.univ ×ˢ Set.Ico 0 T) (y, s) =
        fderiv ℝ (Function.uncurry v) (y, s) := fun y s hs ↦ fderivWithin_eq_fderiv
    ((hU.uniqueDiffOn (y, s) ⟨trivial, hs⟩).mono (Set.prod_mono le_rfl Set.Ioo_subset_Ico_self))
    ((hU_at y s hs).differentiableAt (by norm_num))
  have hvx_eq : ∀ y : ℝ, ∀ s ∈ Set.Ioo 0 T, vxWithin v T y s = deriv (fun z ↦ v z s) y :=
    fun y s hs ↦ by
      rw [vxWithin, hf_eq y s hs,
        TauCeti.fderiv_apply_mk_one_zero ((hU_at y s hs).differentiableAt (by norm_num))]; rfl
  have hvt_eq : ∀ y : ℝ, ∀ s ∈ Set.Ioo 0 T, vtWithin v T y s = deriv (v y) s := fun y s hs ↦
    (TauCeti.hasDerivAt_slice_right ((hU_at y s hs).differentiableAt (by norm_num))).deriv.symm ▸
      congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L (0, 1)) (hf_eq y s hs)
  have hD : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry v)) (x, t) :=
    (hL.contDiffAt (hU.mem_nhds (x := (x, t)) ⟨trivial, ht⟩)).differentiableAt one_ne_zero
  have h_vx_y : HasDerivAt (fun y ↦ vxWithin v T y t) (vxxAt v x t) x :=
    (TauCeti.hasDerivAt_fderiv_apply_fst hD (1, 0)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp [vxWithin, hf_eq y t ht])
  have h_vx_s : HasDerivAt (fun s ↦ vxWithin v T x s) (vxtAt v x t) t :=
    (TauCeti.hasDerivAt_fderiv_apply_snd hD (1, 0)).congr_of_eventuallyEq
      (Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht) fun s hs ↦ by simp [vxWithin, hf_eq x s hs])
  have h_vt_y : HasDerivAt (fun y ↦ vtWithin v T y t) (vxtAt v x t) x :=
    ((TauCeti.hasDerivAt_fderiv_apply_fst hD (0, 1)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ show vtWithin v T y t =
        fderiv ℝ (Function.uncurry v) (y, t) (0, 1) by simp [vtWithin, hf_eq y t ht])).congr_deriv
      (((hU_at x t ht).isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1))
  have h_vt_s : HasDerivAt (fun s ↦ vtWithin v T x s) (vttAt v x t) t :=
    (TauCeti.hasDerivAt_fderiv_apply_snd hD (0, 1)).congr_of_eventuallyEq
      (Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht) fun s hs ↦ by simp [vtWithin, hf_eq x s hs])
  exact ⟨hvx_eq x t ht, hvt_eq x t ht, h_vx_y, h_vx_s, h_vt_y, h_vt_s,
    (h_vx_y.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ (hvx_eq y t ht).symm)).deriv.symm,
    (h_vt_s.congr_of_eventuallyEq (Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht)
      fun s hs ↦ (hvt_eq x s hs).symm)).deriv.symm⟩

private lemma eqOn_Icc_zero_of_eqOn_Ioo {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : ContinuousOn g (Icc a b)) (h_open : ∀ x ∈ Ioo a b, g x = 0) :
    ∀ x ∈ Icc a b, g x = 0 := by
  have hsub : closure (Ioo a b) ⊆ Icc a b ∩ g ⁻¹' {0} := closure_minimal
    (fun y hy ↦ ⟨Ioo_subset_Icc_self hy, h_open y hy⟩)
    (hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
  exact fun x hx ↦ (hsub ((closure_Ioo hab.ne).symm ▸ hx)).2

private lemma Ico_mem_nhdsLT {t : ℝ} (ht : 0 < t) : Ico 0 t ∈ 𝓝[<] t :=
  Filter.mem_of_superset
    (Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds ht)) self_mem_nhdsWithin)
    fun _ h ↦ ⟨h.1.le, h.2⟩

private lemma energy_strip_zero_extension {v vx vt e f et : ℝ → ℝ → ℝ}
    {rBound sBound : ℝ → ℝ} {A B t₀ τ₀ τ₁ lam : ℝ}
    (hτ₀_nn : 0 ≤ τ₀) (hτ₀_τ₁ : τ₀ < τ₁) (hτ₁_lt : τ₁ < t₀)
    (hr_cont : Continuous rBound) (hs_cont : Continuous sBound)
    (hr_deriv : ∀ t : ℝ, HasDerivAt rBound lam t) (hs_deriv : ∀ t : ℝ, HasDerivAt sBound (-lam) t)
    (hrs_mono : ∀ {t₁ t₂ : ℝ}, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ t₀ →
      Icc (rBound t₂) (sBound t₂) ⊆ Icc (rBound t₁) (sBound t₁))
    (hsub_rect : ∀ {t : ℝ}, t ∈ Icc 0 t₀ → Icc (rBound t) (sBound t) ⊆ Icc A B)
    (hrs_lt : ∀ {t : ℝ}, t < t₀ → rBound t < sBound t)
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc A B ×ˢ Icc 0 t₀))
    (he_cont : ContinuousOn (Function.uncurry e) (Icc A B ×ˢ Icc 0 t₀))
    (het_cont : ContinuousOn (Function.uncurry et) (Icc A B ×ˢ Ioo 0 t₀))
    (hdt_v : ∀ x ∈ Icc A B, ∀ t ∈ Ioo 0 t₀, HasDerivAt (v x) (vt x t) t)
    (hdt_e : ∀ x ∈ Icc A B, ∀ t ∈ Ioo 0 t₀, HasDerivAt (fun τ ↦ e x τ) (et x t) t)
    (hdx_f : ∀ x ∈ Icc A B, ∀ t ∈ Ioo 0 t₀, HasDerivAt (fun y ↦ f y t) (-et x t) x)
    (he_zero : ∀ x ∈ Icc A B, ∀ t ∈ Icc 0 t₀, vx x t = 0 → vt x t = 0 → e x t = 0)
    (hv_τ₀ : ∀ x ∈ Icc (rBound τ₀) (sBound τ₀), v x τ₀ = 0)
    (hτ₀_vx : ∀ x ∈ Icc (rBound τ₀) (sBound τ₀), vx x τ₀ = 0)
    (hτ₀_vt : ∀ x ∈ Icc (rBound τ₀) (sBound τ₀), vt x τ₀ = 0)
    (hcoerc_strip : ∀ t ∈ Icc τ₀ τ₁, ∀ x ∈ Icc (rBound τ₀) (sBound τ₀),
      (1 / 4 : ℝ) * (vt x t ^ 2 + vx x t ^ 2) ≤ e x t ∧ |f x t| ≤ lam * e x t) :
    ∀ t ∈ Icc τ₀ τ₁, ∀ x ∈ Icc (rBound t) (sBound t), v x t = 0 := by
  let E : ℝ → ℝ := fun t ↦ ∫ x in (rBound t)..(sBound t), e x t
  have hτ₀_mem : τ₀ ∈ Icc 0 t₀ := ⟨hτ₀_nn, (hτ₀_τ₁.trans hτ₁_lt).le⟩
  have hE_cont : ContinuousOn E (Icc τ₀ τ₁) :=
    intervalIntegral.continuousOn_integral_of_continuousOn
      (he_cont.mono (Set.prod_mono le_rfl fun t ht ↦ ⟨hτ₀_nn.trans ht.1, ht.2.trans hτ₁_lt.le⟩))
      hr_cont.continuousOn hs_cont.continuousOn
      (fun t ht ↦ hsub_rect ⟨hτ₀_nn.trans ht.1, ht.2.trans hτ₁_lt.le⟩
        ⟨le_rfl, (hrs_lt (ht.2.trans_lt hτ₁_lt)).le⟩)
      (fun t ht ↦ hsub_rect ⟨hτ₀_nn.trans ht.1, ht.2.trans hτ₁_lt.le⟩
        ⟨(hrs_lt (ht.2.trans_lt hτ₁_lt)).le, le_rfl⟩)
  have hE_deriv : ∀ t ∈ interior (Icc τ₀ τ₁),
      HasDerivAt E (e (sBound t) t * (-lam) - e (rBound t) t * lam +
        (f (rBound t) t - f (sBound t) t)) t ∧
        e (sBound t) t * (-lam) - e (rBound t) t * lam + (f (rBound t) t - f (sBound t) t) ≤ 0 := by
    intro t ht_int; rw [interior_Icc] at ht_int
    have ht_Ioo : t ∈ Ioo 0 t₀ := ⟨hτ₀_nn.trans_lt ht_int.1, ht_int.2.trans hτ₁_lt⟩
    let ρ : ℝ := min (t - τ₀) (τ₁ - t) / 2
    have hρ_pos : 0 < ρ := div_pos (lt_min (sub_pos.mpr ht_int.1) (sub_pos.mpr ht_int.2)) two_pos
    have hρ1 : ρ ≤ (t - τ₀) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) two_pos.le
    have hρ2 : ρ ≤ (τ₁ - t) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) two_pos.le
    have hsub_ρ : Icc (t - ρ) (t + ρ) ⊆ Ioo 0 t₀ := fun τ hτ ↦
      ⟨hτ₀_nn.trans_lt (by linarith [hτ.1, ht_int.1]),
        (by linarith [hτ.2, ht_int.2] : τ < τ₁).trans hτ₁_lt⟩
    have hleib := intervalIntegral.hasDerivAt_integral_of_continuousOn hρ_pos
      (he_cont.mono (Set.prod_mono le_rfl fun _ hτ ↦ Ioo_subset_Icc_self (hsub_ρ hτ)))
      (het_cont.mono (Set.prod_mono le_rfl hsub_ρ)) (fun x hx τ hτ ↦ hdt_e x hx τ (hsub_ρ hτ))
      (Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht_Ioo) fun τ hτ ↦
        hsub_rect (Ioo_subset_Icc_self hτ) ⟨le_rfl, (hrs_lt hτ.2).le⟩)
      (Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht_Ioo) fun τ hτ ↦
        hsub_rect (Ioo_subset_Icc_self hτ) ⟨(hrs_lt hτ.2).le, le_rfl⟩) (hr_deriv t) (hs_deriv t)
    have hflux_int : (∫ x in (rBound t)..(sBound t), et x t) = f (rBound t) t - f (sBound t) t := by
      have h_ftc : ∀ x ∈ uIcc (rBound t) (sBound t), HasDerivAt (fun y ↦ -f y t) (et x t) x :=
        fun x hx ↦ by
          rw [uIcc_of_le (hrs_lt ht_Ioo.2).le] at hx
          exact ((hdx_f x (hsub_rect (Ioo_subset_Icc_self ht_Ioo) hx) t
            ht_Ioo).fun_neg).congr_deriv (neg_neg _)
      have het_slice : ContinuousOn (fun x ↦ et x t) (uIcc (rBound t) (sBound t)) := by
        rw [uIcc_of_le (hrs_lt ht_Ioo.2).le]
        exact het_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun x hx ↦ ⟨hsub_rect (Ioo_subset_Icc_self ht_Ioo) hx, ht_Ioo⟩
      linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt h_ftc het_slice.intervalIntegrable]
    have hr_bd := (hcoerc_strip t (Ioo_subset_Icc_self ht_int) (rBound t) (hrs_mono hτ₀_nn
      ht_int.1.le (ht_int.2.le.trans hτ₁_lt.le) ⟨le_rfl, (hrs_lt ht_Ioo.2).le⟩)).2
    have hs_bd := (hcoerc_strip t (Ioo_subset_Icc_self ht_int) (sBound t) (hrs_mono hτ₀_nn
      ht_int.1.le (ht_int.2.le.trans hτ₁_lt.le) ⟨(hrs_lt ht_Ioo.2).le, le_rfl⟩)).2
    rw [hflux_int] at hleib; exact ⟨hleib, by linarith [(abs_le.mp hr_bd).2, (abs_le.mp hs_bd).1]⟩
  have hE_anti : AntitoneOn E (Icc τ₀ τ₁) := antitoneOn_of_deriv_nonpos (convex_Icc τ₀ τ₁) hE_cont
    (fun t ht ↦ (hE_deriv t ht).1.differentiableAt.differentiableWithinAt)
    fun t ht ↦ by rw [(hE_deriv t ht).1.deriv]; exact (hE_deriv t ht).2
  have hE_τ₀ : E τ₀ = 0 := by
    have h_zero : EqOn (fun x ↦ e x τ₀) 0 (uIcc (rBound τ₀) (sBound τ₀)) := fun x hx ↦ by
      rw [uIcc_of_le (hrs_lt (hτ₀_τ₁.trans hτ₁_lt)).le] at hx
      exact he_zero x (hsub_rect hτ₀_mem hx) τ₀ hτ₀_mem (hτ₀_vx x hx) (hτ₀_vt x hx)
    exact (intervalIntegral.integral_congr h_zero).trans (by simp)
  have hvt_zero : ∀ t ∈ Icc τ₀ τ₁, ∀ x ∈ Icc (rBound t) (sBound t), vt x t = 0 := by
    intro t ht x hx
    have ht_Icc : t ∈ Icc 0 t₀ := ⟨hτ₀_nn.trans ht.1, ht.2.trans hτ₁_lt.le⟩
    have h_nn : ∀ y ∈ Icc (rBound t) (sBound t), (1 / 4 : ℝ) * (vt y t ^ 2 + vx y t ^ 2) ≤ e y t :=
      fun y hy ↦ (hcoerc_strip t ht y (hrs_mono hτ₀_nn ht.1 ht_Icc.2 hy)).1
    have he_nn : ∀ y ∈ Icc (rBound t) (sBound t), 0 ≤ e y t := fun y hy ↦
      le_trans (by positivity) (h_nn y hy)
    have hEt_eq : E t = 0 := le_antisymm
      (by linarith [hE_anti ⟨le_rfl, hτ₀_τ₁.le⟩ ht ht.1, hE_τ₀])
      (intervalIntegral.integral_nonneg (hrs_lt (ht.2.trans_lt hτ₁_lt)).le he_nn)
    have he_zero_pt : e x t = 0 := by
      by_contra hne
      have he_sc : ContinuousOn (fun y ↦ e y t) (Icc (rBound t) (sBound t)) := he_cont.comp
        (continuousOn_id.prodMk continuousOn_const) fun y hy ↦ ⟨hsub_rect ht_Icc hy, ht_Icc⟩
      linarith [intervalIntegral.integral_pos (hrs_lt (ht.2.trans_lt hτ₁_lt)) he_sc
        (fun y hy ↦ he_nn y (Ioc_subset_Icc_self hy))
        ⟨x, hx, lt_of_le_of_ne (he_nn x hx) (Ne.symm hne)⟩]
    have hsq_le : vt x t ^ 2 + vx x t ^ 2 ≤ 0 := by linarith [h_nn x hx]
    nlinarith [sq_nonneg (vt x t), sq_nonneg (vx x t)]
  intro t ht x hx; rcases eq_or_lt_of_le ht.1 with rfl | hgt; · exact hv_τ₀ x hx
  have hx_AB := hsub_rect ⟨hτ₀_nn.trans ht.1, ht.2.trans hτ₁_lt.le⟩ hx
  have hv_sc : ContinuousOn (v x) (Icc τ₀ t) :=
    hv_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun τ hτ ↦ ⟨hx_AB, ⟨hτ₀_nn.trans hτ.1, hτ.2.trans (ht.2.trans hτ₁_lt.le)⟩⟩
  have hτ_mem : ∀ τ ∈ interior (Icc τ₀ t), τ ∈ Ioo 0 t₀ := fun τ hτ ↦ by
    rw [interior_Icc] at hτ
    exact ⟨hτ₀_nn.trans_lt hτ.1, lt_trans (LT.lt.trans_le hτ.2 ht.2) hτ₁_lt⟩
  have hd0 : ∀ τ ∈ interior (Icc τ₀ t), deriv (v x) τ = 0 := fun τ hτ ↦ by
    have hτ' := hτ; rw [interior_Icc] at hτ'
    rw [(hdt_v x hx_AB τ (hτ_mem τ hτ)).deriv]
    exact hvt_zero τ ⟨hτ'.1.le, hτ'.2.le.trans ht.2⟩ x
      (hrs_mono (hτ₀_nn.trans hτ'.1.le) hτ'.2.le (ht.2.trans hτ₁_lt.le) hx)
  have hdi : DifferentiableOn ℝ (v x) (interior (Icc τ₀ t)) := fun τ hτ ↦
    (hdt_v x hx_AB τ (hτ_mem τ hτ)).differentiableAt.differentiableWithinAt
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc τ₀ t) hv_sc hdi fun τ hτ ↦ (hd0 τ hτ).ge
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc τ₀ t) hv_sc hdi fun τ hτ ↦ (hd0 τ hτ).le
  rw [le_antisymm (hanti ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt.le)
    (hmono ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt.le)]
  exact hv_τ₀ x (hrs_mono hτ₀_nn hgt.le (ht.2.trans hτ₁_lt.le) hx)

private lemma cone_vanishing_of_energy_flux {v vx vt : ℝ → ℝ → ℝ} (e f et : ℝ → ℝ → ℝ)
    {t₀ x₀ lam : ℝ} (ht₀ : 0 < t₀) (hlam : 1 < lam)
    (hv_cont : ContinuousOn (Function.uncurry v)
      (Icc (x₀ - lam * t₀) (x₀ + lam * t₀) ×ˢ Icc 0 t₀))
    (hvx_cont : ContinuousOn (Function.uncurry vx)
      (Icc (x₀ - lam * t₀) (x₀ + lam * t₀) ×ˢ Icc 0 t₀))
    (hvt_cont : ContinuousOn (Function.uncurry vt)
      (Icc (x₀ - lam * t₀) (x₀ + lam * t₀) ×ˢ Icc 0 t₀))
    (he_cont : ContinuousOn (Function.uncurry e)
      (Icc (x₀ - lam * t₀) (x₀ + lam * t₀) ×ˢ Icc 0 t₀))
    (het_cont : ContinuousOn (Function.uncurry et)
      (Icc (x₀ - lam * t₀) (x₀ + lam * t₀) ×ˢ Ioo 0 t₀))
    (hdx_v : ∀ x ∈ Icc (x₀ - lam * t₀) (x₀ + lam * t₀), ∀ t ∈ Icc 0 t₀,
      HasDerivAt (fun y ↦ v y t) (vx x t) x)
    (hdt_v : ∀ x ∈ Icc (x₀ - lam * t₀) (x₀ + lam * t₀), ∀ t ∈ Ioo 0 t₀,
      HasDerivAt (v x) (vt x t) t)
    (hdt_e : ∀ x ∈ Icc (x₀ - lam * t₀) (x₀ + lam * t₀), ∀ t ∈ Ioo 0 t₀,
      HasDerivAt (fun τ ↦ e x τ) (et x t) t)
    (hdx_f : ∀ x ∈ Icc (x₀ - lam * t₀) (x₀ + lam * t₀), ∀ t ∈ Ioo 0 t₀,
      HasDerivAt (fun y ↦ f y t) (-et x t) x)
    (he_zero : ∀ x ∈ Icc (x₀ - lam * t₀) (x₀ + lam * t₀), ∀ t ∈ Icc 0 t₀,
      vx x t = 0 → vt x t = 0 → e x t = 0)
    (hcoerc : ∃ δ > 0, ∀ x ∈ Icc (x₀ - lam * t₀) (x₀ + lam * t₀), ∀ t ∈ Icc 0 t₀,
      |vx x t| ≤ δ → |vt x t| ≤ δ →
        (1 / 4 : ℝ) * (vt x t ^ 2 + vx x t ^ 2) ≤ e x t ∧ |f x t| ≤ lam * e x t)
    (hv_init : ∀ x ∈ Icc (x₀ - lam * t₀) (x₀ + lam * t₀), v x 0 = 0)
    (hvt_init : ∀ x ∈ Icc (x₀ - lam * t₀) (x₀ + lam * t₀), vt x 0 = 0) : v x₀ t₀ = 0 := by
  let r : ℝ → ℝ := fun t ↦ x₀ - lam * (t₀ - t); let s : ℝ → ℝ := fun t ↦ x₀ + lam * (t₀ - t)
  let A : ℝ := x₀ - lam * t₀; let B : ℝ := x₀ + lam * t₀
  have hr0 : r 0 = A := by simp [r, A]
  have hs0 : s 0 = B := by simp [s, B]
  have hr_cont : Continuous r := by unfold r; fun_prop
  have hs_cont : Continuous s := by unfold s; fun_prop
  have hr_deriv : ∀ t : ℝ, HasDerivAt r lam t := fun t ↦
    ((hasDerivAt_const t x₀).sub
      (((hasDerivAt_const t t₀).sub (hasDerivAt_id t)).const_mul lam)).congr_deriv (by ring)
  have hs_deriv : ∀ t : ℝ, HasDerivAt s (-lam) t := fun t ↦
    ((hasDerivAt_const t x₀).add
      (((hasDerivAt_const t t₀).sub (hasDerivAt_id t)).const_mul lam)).congr_deriv (by ring)
  have hrs_mono : ∀ {t₁ t₂ : ℝ}, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ t₀ →
      Icc (r t₂) (s t₂) ⊆ Icc (r t₁) (s t₁) :=
    fun _ _ _ x hx ↦ ⟨by dsimp [r]; nlinarith [hx.1], by dsimp [s]; nlinarith [hx.2]⟩
  have hsub_rect : ∀ {t : ℝ}, t ∈ Icc 0 t₀ → Icc (r t) (s t) ⊆ Icc A B := fun {t} ht ↦ by
    rw [← hr0, ← hs0]; exact hrs_mono le_rfl ht.1 ht.2
  have hrs_lt : ∀ {t : ℝ}, t < t₀ → r t < s t := fun {t} ht ↦ by dsimp [r, s]; nlinarith
  let S : Set ℝ := {τ ∈ Icc 0 t₀ | ∀ t ∈ Icc 0 τ, ∀ x ∈ Icc (r t) (s t), v x t = 0}
  have hS0 : (0 : ℝ) ∈ S := ⟨⟨le_rfl, ht₀.le⟩, fun t ht x hx ↦ by
    obtain rfl : t = 0 := le_antisymm ht.2 ht.1; rw [hr0, hs0] at hx; exact hv_init x hx⟩
  have hS_bdd : BddAbove S := ⟨t₀, fun _ hτ ↦ hτ.1.2⟩
  set τ₀ : ℝ := sSup S
  have hτ₀_mem_Icc : τ₀ ∈ Icc 0 t₀ := ⟨le_csSup hS_bdd hS0, csSup_le ⟨0, hS0⟩ fun _ hτ ↦ hτ.1.2⟩
  have hτ₀_in : τ₀ ∈ S := by
    rcases eq_or_lt_of_le hτ₀_mem_Icc.1 with h0 | hpos; · rw [← h0]; exact hS0
    refine ⟨hτ₀_mem_Icc, fun t ht x hx ↦ ?_⟩
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · obtain ⟨τ, hτS, htτ⟩ := exists_lt_of_lt_csSup ⟨0, hS0⟩ hlt; exact hτS.2 t ⟨ht.1, htτ.le⟩ x hx
    · have hx_AB := hsub_rect hτ₀_mem_Icc hx
      have h_lim := ((hv_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun τ hτ ↦ ⟨hx_AB, hτ⟩).continuousWithinAt hτ₀_mem_Icc).tendsto.mono_left
        (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ico_mem_nhdsLT hpos)
          fun _ hτ ↦ ⟨hτ.1, hτ.2.le.trans hτ₀_mem_Icc.2⟩))
      have h_zero : (v x) =ᶠ[𝓝[<] τ₀] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ico_mem_nhdsLT hpos] with τ hτ
        obtain ⟨τ', hτ'S, hττ'⟩ := exists_lt_of_lt_csSup ⟨0, hS0⟩ hτ.2
        exact hτ'S.2 τ ⟨hτ.1, hττ'.le⟩ x (hrs_mono hτ.1 hτ.2.le hτ₀_mem_Icc.2 hx)
      exact tendsto_nhds_unique h_lim (tendsto_const_nhds.congr' h_zero.symm)
  by_contra h_ne
  have hτ₀_lt : τ₀ < t₀ := lt_of_le_of_ne hτ₀_mem_Icc.2 fun h_eq ↦ h_ne <| by
    rw [← h_eq]; exact hτ₀_in.2 τ₀ ⟨hτ₀_mem_Icc.1, le_rfl⟩ x₀ (by rw [h_eq]; simp [r, s])
  have hτ₀_vx : ∀ x ∈ Icc (r τ₀) (s τ₀), vx x τ₀ = 0 := by
    refine eqOn_Icc_zero_of_eqOn_Ioo (hrs_lt hτ₀_lt)
      (hvx_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun y hy ↦ ⟨hsub_rect hτ₀_mem_Icc hy, hτ₀_mem_Icc⟩) fun x hx ↦ ?_
    have hev : (fun y ↦ v y τ₀) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds hx)
        fun y hy ↦ hτ₀_in.2 τ₀ ⟨hτ₀_mem_Icc.1, le_rfl⟩ y (Ioo_subset_Icc_self hy)
    exact (hdx_v x (hsub_rect hτ₀_mem_Icc (Ioo_subset_Icc_self hx)) τ₀ hτ₀_mem_Icc).unique
      ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev)
  have hτ₀_vt : ∀ x ∈ Icc (r τ₀) (s τ₀), vt x τ₀ = 0 := by
    rcases eq_or_lt_of_le hτ₀_mem_Icc.1 with h0 | hpos
    · rw [← h0, hr0, hs0]; exact hvt_init
    refine eqOn_Icc_zero_of_eqOn_Ioo (hrs_lt hτ₀_lt)
      (hvt_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun y hy ↦ ⟨hsub_rect hτ₀_mem_Icc hy, hτ₀_mem_Icc⟩) fun x hx ↦ ?_
    have hev : (v x) =ᶠ[𝓝[<] τ₀] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ico_mem_nhdsLT hpos,
        nhdsWithin_le_nhds (hr_cont.continuousAt.eventually (Iio_mem_nhds hx.1)),
        nhdsWithin_le_nhds (hs_cont.continuousAt.eventually (Ioi_mem_nhds hx.2))]
        with τ hτ hrx hxs
      exact hτ₀_in.2 τ ⟨hτ.1, hτ.2.le⟩ x ⟨hrx.le, hxs.le⟩
    have hdt := (hdt_v x (hsub_rect hτ₀_mem_Icc (Ioo_subset_Icc_self hx)) τ₀
      ⟨hpos, hτ₀_lt⟩).hasDerivWithinAt (s := Iio τ₀)
    have hd0 := (hasDerivWithinAt_const τ₀ (Iio τ₀) (0 : ℝ)).congr_of_eventuallyEq hev
      (hτ₀_in.2 τ₀ ⟨hτ₀_mem_Icc.1, le_rfl⟩ x (Ioo_subset_Icc_self hx))
    rw [← hdt.derivWithin (uniqueDiffWithinAt_Iio τ₀),
      hd0.derivWithin (uniqueDiffWithinAt_Iio τ₀)]
  obtain ⟨δ, hδ_pos, hδ⟩ := hcoerc
  obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hvx_cont) δ hδ_pos
  obtain ⟨η₂, hη₂_pos, hη₂⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hvt_cont) δ hδ_pos
  let η : ℝ := min η₁ η₂; let τ₁ : ℝ := min ((τ₀ + t₀) / 2) (τ₀ + η / 2)
  have hη_pos : 0 < η := lt_min hη₁_pos hη₂_pos
  have hτ₀_τ₁ : τ₀ < τ₁ := lt_min (by linarith) (by linarith)
  have hτ₁_lt : τ₁ < t₀ := (min_le_left _ _).trans_lt (by linarith)
  have hτ₁_η : τ₁ - τ₀ < η := by linarith [min_le_right ((τ₀ + t₀) / 2) (τ₀ + η / 2)]
  have hcoerc_strip : ∀ t ∈ Icc τ₀ τ₁, ∀ x ∈ Icc (r τ₀) (s τ₀),
      (1 / 4 : ℝ) * (vt x t ^ 2 + vx x t ^ 2) ≤ e x t ∧ |f x t| ≤ lam * e x t := by
    intro t ht x hx
    have hx_AB := hsub_rect hτ₀_mem_Icc hx
    have ht_Icc : t ∈ Icc 0 t₀ := ⟨hτ₀_mem_Icc.1.trans ht.1, ht.2.trans hτ₁_lt.le⟩
    have hdist : dist (x, t) (x, τ₀) < η := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _),
        abs_of_nonneg (sub_nonneg.mpr ht.1)]
      exact (sub_le_sub_right ht.2 τ₀).trans_lt hτ₁_η
    have hvx_bd : |vx x t| < δ := by
      simpa [Real.dist_eq, hτ₀_vx x hx] using
        (hη₁ (x, t) ⟨hx_AB, ht_Icc⟩ (x, τ₀) ⟨hx_AB, hτ₀_mem_Icc⟩
          (hdist.trans_le (min_le_left _ _)))
    have hvt_bd : |vt x t| < δ := by
      simpa [Real.dist_eq, hτ₀_vt x hx] using
        (hη₂ (x, t) ⟨hx_AB, ht_Icc⟩ (x, τ₀) ⟨hx_AB, hτ₀_mem_Icc⟩
          (hdist.trans_le (min_le_right _ _)))
    exact hδ x hx_AB t ht_Icc hvx_bd.le hvt_bd.le
  have hext := energy_strip_zero_extension (vx := vx) hτ₀_mem_Icc.1 hτ₀_τ₁ hτ₁_lt hr_cont hs_cont
    hr_deriv hs_deriv hrs_mono hsub_rect hrs_lt hv_cont he_cont het_cont hdt_v hdt_e hdx_f he_zero
    (fun x hx ↦ hτ₀_in.2 τ₀ ⟨hτ₀_mem_Icc.1, le_rfl⟩ x hx) hτ₀_vx hτ₀_vt hcoerc_strip
  have hτ₁_in : τ₁ ∈ S := ⟨⟨hτ₀_mem_Icc.1.trans hτ₀_τ₁.le, hτ₁_lt.le⟩, fun t ht x hx ↦ by
    rcases le_or_gt t τ₀ with hle | hgt; · exact hτ₀_in.2 t ⟨ht.1, hle⟩ x hx
    · exact hext t ⟨hgt.le, ht.2⟩ x hx⟩
  linarith [le_csSup hS_bdd hτ₁_in]

private lemma quad_flux_bound {lam η u w e fl : ℝ} (hlam : 1 < lam)
    (hη_pos : 0 < η) (hη_lt : η < 1 / 4) (hη_bd : (2 * lam + 1) * η ≤ (lam - 1) / 2)
    (he : (1 / 2 : ℝ) * u ^ 2 + (1 / 2 - η) * w ^ 2 ≤ e) (hfl : |fl| ≤ (1 + η) * |w| * |u|) :
    (1 / 4 : ℝ) * (u ^ 2 + w ^ 2) ≤ e ∧ |fl| ≤ lam * e := by
  have h1 : (1 / 4 : ℝ) * (u ^ 2 + w ^ 2) ≤ (1 / 2 : ℝ) * u ^ 2 + (1 / 2 - η) * w ^ 2 := by
    nlinarith [sq_nonneg w]
  have h2 : (1 + η) * |w| * |u| ≤ lam * ((1 / 2 : ℝ) * u ^ 2 + (1 / 2 - η) * w ^ 2) := by
    have h3η : 3 * η ≤ (2 * lam + 1) * η := mul_le_mul_of_nonneg_right (by linarith) hη_pos.le
    have hc1 : 0 ≤ (lam - 1 - η) / 2 := by linarith
    have hc2 : 0 ≤ (lam - 1 - (2 * lam + 1) * η) / 2 := by linarith
    have hc3 : 0 ≤ (1 + η) / 2 := by linarith
    have hpos : 0 ≤ ((lam - 1 - η) / 2) * u ^ 2 + ((lam - 1 - (2 * lam + 1) * η) / 2) * w ^ 2 +
        ((1 + η) / 2) * (|u| - |w|) ^ 2 := by positivity
    rw [sub_sq, sq_abs u, sq_abs w] at hpos; linarith
  exact ⟨h1.trans he, hfl.trans (h2.trans (mul_le_mul_of_nonneg_left he (by linarith)))⟩

private lemma exists_delta_energy_flux {p A lam : ℝ} (hp : 1 < p) (hA : 0 ≤ A) (hlam : 1 < lam) :
    ∃ δ > 0, ∀ u w : ℝ, |w| ≤ δ → |u| ≤ δ →
      ((1 / 4 : ℝ) * (u ^ 2 + w ^ 2) ≤ (1 / 2 : ℝ) * u ^ 2 + spaceEnergyPot A p w ∧
        |-spaceFlux A p w * u| ≤ lam * ((1 / 2 : ℝ) * u ^ 2 + spaceEnergyPot A p w)) ∧
      ((1 / 4 : ℝ) * (u ^ 2 + w ^ 2) ≤ timeEnergyPot A p u + (1 / 2 : ℝ) * w ^ 2 ∧
        |-w * u| ≤ lam * (timeEnergyPot A p u + (1 / 2 : ℝ) * w ^ 2)) := by
  let η : ℝ := (lam - 1) / (4 * lam + 2); let M : ℝ := (A + 1) / p
  have hη_pos : 0 < η := div_pos (by linarith) (by linarith)
  have hη_lt : η < 1 / 4 := by dsimp [η]; rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hη_bd : (2 * lam + 1) * η ≤ (lam - 1) / 2 := by
    dsimp [η]; rw [mul_div_assoc']; field_simp [show 4 * lam + 2 ≠ 0 by linarith]; linarith
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  have hM_pos : 0 < M := div_pos (by linarith) hp_pos
  let δ : ℝ := (η / M) ^ (1 / (p - 1))
  have hδ_pow : δ ^ (p - 1) = η / M := by
    dsimp [δ]; rw [← Real.rpow_mul (div_pos hη_pos hM_pos).le, one_div_mul_cancel hp1_pos.ne',
      Real.rpow_one]
  have hr_bd : ∀ r : ℝ, |r| ≤ δ → (A / p) * |r| ^ (p - 1) ≤ η := fun r hr ↦ by
    calc (A / p) * |r| ^ (p - 1) ≤ M * |r| ^ (p - 1) := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by linarith) hp_pos.le) (Real.rpow_nonneg (abs_nonneg r) _)
      _ ≤ M * (η / M) := mul_le_mul_of_nonneg_left
          (hδ_pow ▸ Real.rpow_le_rpow (abs_nonneg r) hr hp1_pos.le) hM_pos.le
      _ = η := by field_simp [hM_pos.ne']
  have hpow_abs : ∀ r : ℝ, |r| ^ p = |r| ^ (p - 1) * |r| := fun r ↦ by
    rcases eq_or_ne r 0 with rfl | hr
    · simp [Real.zero_rpow hp_pos.ne']
    · have h := Real.rpow_add (abs_pos.mpr hr) (p - 1) 1; rwa [Real.rpow_one, sub_add_cancel] at h
  have hpow_sq : ∀ r : ℝ, |r * |r| ^ p| = |r| ^ (p - 1) * r ^ 2 := fun r ↦ by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg r) p), hpow_abs, ← sq_abs r]; ring
  refine ⟨δ, Real.rpow_pos_of_pos (div_pos hη_pos hM_pos) _, fun u w hw hu ↦ ?_⟩
  have hw_pp1 : (A / (p * (p + 1))) * |w| ^ (p - 1) ≤ η := le_trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hA hp_pos (by nlinarith))
      (Real.rpow_nonneg (abs_nonneg w) _)) (hr_bd w hw)
  have hu_p1 : (A / (p + 1)) * |u| ^ (p - 1) ≤ η := le_trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hA hp_pos (by linarith))
      (Real.rpow_nonneg (abs_nonneg u) _)) (hr_bd u hu)
  have h_sp_nl : |(A / (p * (p + 1))) * (w * |w| ^ p)| ≤ η * w ^ 2 := by
    rw [abs_mul, abs_of_nonneg (div_nonneg hA (by positivity)), hpow_sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hw_pp1 (sq_nonneg w)
  have h_sp_pot : (1 / 2 : ℝ) * u ^ 2 + (1 / 2 - η) * w ^ 2 ≤
      (1 / 2 : ℝ) * u ^ 2 + spaceEnergyPot A p w := by
    rw [spaceEnergyPot_def]; linarith [(abs_le.mp h_sp_nl).1]
  have h_sp_flux : |-spaceFlux A p w * u| ≤ (1 + η) * |w| * |u| := by
    rw [abs_mul, abs_neg, spaceFlux_def]
    have hterm : |(A / p) * |w| ^ p| ≤ η * |w| := by
      rw [abs_mul, abs_of_nonneg (div_nonneg hA hp_pos.le),
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg w) p), hpow_abs, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hr_bd w hw) (abs_nonneg w)
    exact mul_le_mul_of_nonneg_right (by linarith [abs_add_le w ((A / p) * |w| ^ p)]) (abs_nonneg u)
  have h_tm_nl : |(A / (p + 1)) * (u * |u| ^ p)| ≤ η * u ^ 2 := by
    rw [abs_mul, abs_of_nonneg (div_nonneg hA (by positivity)), hpow_sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hu_p1 (sq_nonneg u)
  have h_tm_pot : (1 / 2 : ℝ) * w ^ 2 + (1 / 2 - η) * u ^ 2 ≤
      timeEnergyPot A p u + (1 / 2 : ℝ) * w ^ 2 := by
    rw [timeEnergyPot_def]; linarith [(abs_le.mp h_tm_nl).2]
  have h_tm_flux : |-w * u| ≤ (1 + η) * |u| * |w| := by
    rw [abs_mul, abs_neg]
    have hle := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 1 + η by linarith)
      (mul_nonneg (abs_nonneg u) (abs_nonneg w))
    linarith
  have h_sp := quad_flux_bound hlam hη_pos hη_lt hη_bd h_sp_pot h_sp_flux
  have h_tm := quad_flux_bound hlam hη_pos hη_lt hη_bd h_tm_pot h_tm_flux
  exact ⟨h_sp, ⟨by linarith [h_tm.1], h_tm.2⟩⟩

private lemma cone_base_setup {t₀ x₀ σ : ℝ} (ht₀ : 0 < t₀) (hx : t₀ + σ < |x₀|) :
    let lam := 1 + (|x₀| - t₀ - σ) / (2 * t₀)
    1 < lam ∧ ∀ x ∈ Icc (x₀ - lam * t₀) (x₀ + lam * t₀), σ < |x| := by
  intro lam
  have hnum : 0 < |x₀| - t₀ - σ := by linarith
  have hlam : 1 < lam := by dsimp [lam]; linarith [div_pos hnum (mul_pos two_pos ht₀)]
  refine ⟨hlam, fun x hx_mem ↦ ?_⟩
  have hlam_t : lam * t₀ = t₀ + (|x₀| - t₀ - σ) / 2 := by dsimp [lam]; field_simp [ht₀.ne']
  have hdist : |x - x₀| ≤ lam * t₀ :=
    abs_sub_le_iff.mpr ⟨by linarith [hx_mem.2], by linarith [hx_mem.1]⟩
  have htri : |x₀| ≤ |x| + |x - x₀| := by simpa [sub_sub_cancel] using abs_sub x (x - x₀)
  linarith

private lemma deriv_space_eq_zero_of_vanish {v : ℝ → ℝ → ℝ} {T σ : ℝ}
    (hvanish : ∀ x t : ℝ, t ∈ Set.Ico 0 T → t + σ < |x| → v x t = 0)
    {x t : ℝ} (ht : t ∈ Set.Ico 0 T) (hx : t + σ < |x|) :
    deriv (fun y ↦ v y t) x = 0 ∧ deriv (deriv (fun y ↦ v y t)) x = 0 := by
  let δ : ℝ := |x| - (t + σ)
  have hδ : 0 < δ := sub_pos.mpr hx
  have hball : ∀ y ∈ Metric.ball x δ, (fun z ↦ v z t) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := fun y hy ↦ by
    have hρ : 0 < δ - |y - x| := sub_pos.mpr (by simpa [Real.dist_eq] using Metric.mem_ball.mp hy)
    filter_upwards [Metric.ball_mem_nhds y hρ] with z hz
    have h1 : |z - y| < δ - |y - x| := by simpa [Real.dist_eq] using Metric.mem_ball.mp hz
    have hzx : |z - x| < δ := (abs_sub_le z y x).trans_lt (by linarith)
    have htri : |x| ≤ |z| + |z - x| := by simpa [sub_sub_cancel] using abs_sub z (z - x)
    exact hvanish z t ht (by dsimp [δ] at hzx; linarith)
  have hd1 : ∀ y ∈ Metric.ball x δ, deriv (fun z ↦ v z t) y = 0 :=
    fun y hy ↦ by simpa using (hball y hy).deriv_eq
  exact ⟨hd1 x (Metric.mem_ball_self hδ),
    by simpa using (Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds x hδ) hd1).deriv_eq⟩

private lemma deriv_time_eq_zero_of_vanish {v : ℝ → ℝ → ℝ} {T σ : ℝ}
    (hvanish : ∀ x t : ℝ, t ∈ Set.Ico 0 T → t + σ < |x| → v x t = 0)
    {x t : ℝ} (ht : t ∈ Set.Ioo 0 T) (hx : t + σ < |x|) :
    deriv (v x) t = 0 ∧ deriv (fun s ↦ deriv (v x) s) t = 0 := by
  let δ : ℝ := min (|x| - (t + σ)) (min t (T - t))
  have hδ : 0 < δ := lt_min (sub_pos.mpr hx) (lt_min ht.1 (sub_pos.mpr ht.2))
  have hev : v x =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Metric.ball_mem_nhds t hδ] with s hs
    have hst : |s - t| < δ := by simpa [Real.dist_eq] using Metric.mem_ball.mp hs
    rcases lt_min_iff.mp hst with ⟨h1, h23⟩; rcases lt_min_iff.mp h23 with ⟨h2, h3⟩
    exact hvanish x s ⟨by linarith [(abs_lt.mp h2).1], by linarith [(abs_lt.mp h3).2]⟩
      (by linarith [(abs_lt.mp h1).2])
  have hd2_ev : deriv (v x) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
    hev.eventually_nhds.mono fun _ h ↦ (EventuallyEq.deriv_eq h).trans (by simp)
  exact ⟨by simpa using hev.deriv_eq, by simpa using hd2_ev.deriv_eq⟩

private lemma cone_vanishing_of_c2_energy_flux {T σ x t lam : ℝ} {v : ℝ → ℝ → ℝ}
    {f₀ g₀ : ℝ → ℝ} (hv_cd : ContDiffOn ℝ 2 (Function.uncurry v) (Set.univ ×ˢ Set.Ico 0 T))
    (hv_init : ∀ y : ℝ, v y 0 = f₀ y) (hv_vel : ∀ y : ℝ, derivWithin (v y) (Set.Ici 0) 0 = g₀ y)
    (hf₀ : ∀ y : ℝ, σ < |y| → f₀ y = 0) (hg₀ : ∀ y : ℝ, σ < |y| → g₀ y = 0)
    (ht_pos : 0 < t) (ht_lt : t < T) (hlam : 1 < lam)
    (hbase : ∀ y ∈ Icc (x - lam * t) (x + lam * t), σ < |y|) (e f et : ℝ → ℝ → ℝ)
    (he_cont : ContinuousOn (Function.uncurry e) (Icc (x - lam * t) (x + lam * t) ×ˢ Icc 0 t))
    (het_cont : ContinuousOn (Function.uncurry et) (Icc (x - lam * t) (x + lam * t) ×ˢ Ioo 0 t))
    (hdt_e : ∀ y ∈ Icc (x - lam * t) (x + lam * t), ∀ τ ∈ Ioo 0 t,
      HasDerivAt (fun s ↦ e y s) (et y τ) τ)
    (hdx_f : ∀ y ∈ Icc (x - lam * t) (x + lam * t), ∀ τ ∈ Ioo 0 t,
      HasDerivAt (fun z ↦ f z τ) (-et y τ) y)
    (he_zero : ∀ y ∈ Icc (x - lam * t) (x + lam * t), ∀ τ ∈ Icc 0 t,
      vxWithin v T y τ = 0 → vtWithin v T y τ = 0 → e y τ = 0)
    (hcoerc : ∃ δ > 0, ∀ y ∈ Icc (x - lam * t) (x + lam * t), ∀ τ ∈ Icc 0 t,
      |vxWithin v T y τ| ≤ δ → |vtWithin v T y τ| ≤ δ →
        (1 / 4 : ℝ) * (vtWithin v T y τ ^ 2 + vxWithin v T y τ ^ 2) ≤ e y τ ∧
          |f y τ| ≤ lam * e y τ) :
    v x t = 0 := by
  have hT_pos : 0 < T := ht_pos.trans ht_lt
  have hrect_Ico : Icc (x - lam * t) (x + lam * t) ×ˢ Icc 0 t ⊆ Set.univ ×ˢ Set.Ico 0 T :=
    Set.prod_mono (subset_univ _) fun τ hτ ↦ ⟨hτ.1, hτ.2.trans_lt ht_lt⟩
  obtain ⟨hvx_cont, hvt_cont⟩ := continuousOn_vxWithin_vtWithin hv_cd
  refine cone_vanishing_of_energy_flux e f et ht_pos hlam (hv_cd.continuousOn.mono hrect_Ico)
    (hvx_cont.mono hrect_Ico) (hvt_cont.mono hrect_Ico) he_cont het_cont
    (fun y _ τ hτ ↦ (hasDerivAt_vxWithin_vtWithin_slice hv_cd ⟨hτ.1, hτ.2.trans_lt ht_lt⟩).1)
    (fun y _ τ hτ ↦ ((hasDerivAt_vxWithin_vtWithin_slice hv_cd
      ⟨hτ.1.le, hτ.2.le.trans_lt ht_lt⟩).2).hasDerivAt (Filter.mem_of_superset
        (isOpen_Ioo.mem_nhds ⟨hτ.1, hτ.2.trans ht_lt⟩) fun _ h ↦ Set.Ioo_subset_Ico_self h))
    hdt_e hdx_f he_zero hcoerc
    (fun y hy ↦ by rw [hv_init y]; exact hf₀ y (hbase y hy))
    (fun y hy ↦ by rw [vtWithin_zero_eq hT_pos hv_cd y, hv_vel y]; exact hg₀ y (hbase y hy))

private lemma eq_zero_at_right_endpoint {v : ℝ → ℝ → ℝ} {T σ x t : ℝ}
    (hv_cd : ContDiffOn ℝ 2 (Function.uncurry v) (Set.univ ×ˢ Set.Icc 0 T))
    (hvanish : ∀ s ∈ Set.Ico 0 T, s + σ < |x| → v x s = 0)
    (ht : t ∈ Set.Icc 0 T) (ht_pos : 0 < t) (ht_eq : t = T) (hx : t + σ < |x|) : v x t = 0 := by
  subst ht_eq
  have hcont : ContinuousOn (v x) (Icc 0 t) :=
    hv_cd.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨trivial, hs⟩
  have hlim := (hcont.continuousWithinAt ht).tendsto.mono_left
    (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ico_mem_nhdsLT ht_pos) fun _ h ↦ ⟨h.1, h.2.le⟩))
  have hzero : v x =ᶠ[𝓝[<] t] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Ico_mem_nhdsLT ht_pos] with s hs; exact hvanish s hs (by linarith [hs.2])
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hzero.symm)

/-- **Finite propagation speed for `IsSpaceDerivWaveSolOn`**: if `p > 1`, `A ≥ 0`, and initial
data `f₀, g₀` vanish for `|x| > σ`, then `v x t = 0` whenever `t ∈ [0, T)` and `t + σ < |x|`. -/
theorem IsSpaceDerivWaveSolOn.eq_zero_of_abs_gt {p A T σ : ℝ} {v : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hp : 1 < p) (hA : 0 ≤ A) (hv : IsSpaceDerivWaveSolOn p A T v f₀ g₀)
    (hf₀ : ∀ y : ℝ, σ < |y| → f₀ y = 0) (hg₀ : ∀ y : ℝ, σ < |y| → g₀ y = 0)
    {x t : ℝ} (ht : t ∈ Set.Ico 0 T) (hx : t + σ < |x|) :
    v x t = 0 := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [hv.initial_pos x]; exact hf₀ x (by simpa using hx)
  · obtain ⟨hlam, hbase⟩ := cone_base_setup ht_pos hx
    set lam : ℝ := 1 + (|x| - t - σ) / (2 * t)
    set rect := Icc (x - lam * t) (x + lam * t) ×ˢ Icc 0 t
    have hrect_Ico : rect ⊆ Set.univ ×ˢ Set.Ico 0 T :=
      Set.prod_mono (subset_univ _) fun τ hτ ↦ ⟨hτ.1, hτ.2.trans_lt ht.2⟩
    have hrect_Ioo : Icc (x - lam * t) (x + lam * t) ×ˢ Ioo 0 t ⊆ Set.univ ×ˢ Set.Ioo 0 T :=
      Set.prod_mono (subset_univ _) (Set.Ioo_subset_Ioo_right ht.2.le)
    have hrect_Ioo' := hrect_Ioo.trans (Set.prod_mono le_rfl Set.Ioo_subset_Ico_self)
    obtain ⟨hvx_cont, hvt_cont⟩ := continuousOn_vxWithin_vtWithin hv.1
    obtain ⟨hstrip, _, hvtt_cont, hvxt_cont⟩ := open_strip_derivs hv.1
    let e : ℝ → ℝ → ℝ := fun y τ ↦
      (1 / 2 : ℝ) * vtWithin v T y τ ^ 2 + spaceEnergyPot A p (vxWithin v T y τ)
    let f : ℝ → ℝ → ℝ := fun y τ ↦ -spaceFlux A p (vxWithin v T y τ) * vtWithin v T y τ
    let et : ℝ → ℝ → ℝ := fun y τ ↦
      vtWithin v T y τ * vttAt v y τ + spaceFlux A p (vxWithin v T y τ) * vxtAt v y τ
    have hp_nonneg : 0 ≤ p := (zero_lt_one.trans hp).le
    have he_cont : ContinuousOn (Function.uncurry e) rect := by
      have hvx_r := hvx_cont.mono hrect_Ico
      have hpot :
          ContinuousOn (fun q : ℝ × ℝ ↦ spaceEnergyPot A p (vxWithin v T q.1 q.2)) rect := by
        simp_rw [spaceEnergyPot_apply]
        exact ((hvx_r.pow 2).div_const 2).add
          (continuousOn_const.mul (hvx_r.mul ((hvx_r.abs).rpow_const fun _ _ ↦ Or.inr hp_nonneg)))
      exact (continuousOn_const.mul ((hvt_cont.mono hrect_Ico).pow 2)).add hpot
    have het_cont : ContinuousOn (Function.uncurry et)
        (Icc (x - lam * t) (x + lam * t) ×ˢ Ioo 0 t) := by
      have hvx_r := hvx_cont.mono hrect_Ioo'
      have hflux : ContinuousOn (fun q : ℝ × ℝ ↦ spaceFlux A p (vxWithin v T q.1 q.2))
          (Icc (x - lam * t) (x + lam * t) ×ˢ Ioo 0 t) := by
        simp_rw [spaceFlux_apply]
        exact hvx_r.add (continuousOn_const.mul ((hvx_r.abs).rpow_const fun _ _ ↦ Or.inr hp_nonneg))
      exact ((hvt_cont.mono hrect_Ioo').mul (hvtt_cont.mono hrect_Ioo)).add
        (hflux.mul (hvxt_cont.mono hrect_Ioo))
    refine cone_vanishing_of_c2_energy_flux hv.1 hv.initial_pos hv.initial_vel
      hf₀ hg₀ ht_pos ht.2 hlam hbase e f et he_cont het_cont ?_ ?_
      (fun y _ τ _ hvx0 hvt0 ↦ by simp [e, hvx0, hvt0]) ?_
    · intro y _ τ hτ
      obtain ⟨_, _, _, hvx_s, _, hvt_s, _, _⟩ := hstrip y τ ⟨hτ.1, hτ.2.trans ht.2⟩
      exact (((((hasDerivAt_pow 2 (vtWithin v T y τ)).comp τ hvt_s).const_mul (1 / 2 : ℝ)).add
        ((hasDerivAt_spaceEnergyPot (A := A) hp (vxWithin v T y τ)).comp τ hvx_s))).congr_deriv
        (by dsimp [et]; ring)
    · intro y _ τ hτ
      have hτT : τ ∈ Set.Ioo 0 T := ⟨hτ.1, hτ.2.trans ht.2⟩
      obtain ⟨hvx_eq, _, hvx_y, _, hvt_y, _, hvxx_eq, hvtt_eq⟩ := hstrip y τ hτT
      refine (((hasDerivAt_spaceFlux (A := A) hp (vxWithin v T y τ)).comp y hvx_y).neg.mul
        hvt_y).congr_deriv ?_
      have hpde := hv.pde hτT y; rw [← hvtt_eq, ← hvxx_eq, ← hvx_eq] at hpde
      have hvtt_sub : (1 + A * |vxWithin v T y τ| ^ (p - 2) * vxWithin v T y τ) * vxxAt v y τ =
          vttAt v y τ := by linarith [hpde]
      dsimp [et]; rw [hvtt_sub]; ring
    · obtain ⟨δ, hδ_pos, hδ⟩ := exists_delta_energy_flux hp hA hlam
      exact ⟨δ, hδ_pos, fun y _ τ _ hy1 hy2 ↦ (hδ (vtWithin v T y τ) (vxWithin v T y τ) hy1 hy2).1⟩

/-- Spatial derivative of `IsSpaceDerivWaveSolOn` vanishes outside `t + σ < |x|`. -/
theorem IsSpaceDerivWaveSolOn.deriv_space_eq_zero_of_abs_gt {p A T σ : ℝ} {v : ℝ → ℝ → ℝ}
    {f₀ g₀ : ℝ → ℝ} (hp : 1 < p) (hA : 0 ≤ A) (hv : IsSpaceDerivWaveSolOn p A T v f₀ g₀)
    (hf₀ : ∀ y : ℝ, σ < |y| → f₀ y = 0) (hg₀ : ∀ y : ℝ, σ < |y| → g₀ y = 0)
    {x t : ℝ} (ht : t ∈ Set.Ico 0 T) (hx : t + σ < |x|) : deriv (fun y ↦ v y t) x = 0 :=
  (deriv_space_eq_zero_of_vanish (fun _ _ hs hy ↦ hv.eq_zero_of_abs_gt hp hA hf₀ hg₀ hs hy) ht hx).1

/-- Second spatial derivative of `IsSpaceDerivWaveSolOn` vanishes outside `t + σ < |x|`. -/
theorem IsSpaceDerivWaveSolOn.deriv_deriv_space_eq_zero_of_abs_gt {p A T σ : ℝ} {v : ℝ → ℝ → ℝ}
    {f₀ g₀ : ℝ → ℝ} (hp : 1 < p) (hA : 0 ≤ A) (hv : IsSpaceDerivWaveSolOn p A T v f₀ g₀)
    (hf₀ : ∀ y : ℝ, σ < |y| → f₀ y = 0) (hg₀ : ∀ y : ℝ, σ < |y| → g₀ y = 0)
    {x t : ℝ} (ht : t ∈ Set.Ico 0 T) (hx : t + σ < |x|) : deriv (deriv (fun y ↦ v y t)) x = 0 :=
  (deriv_space_eq_zero_of_vanish (fun _ _ hs hy ↦ hv.eq_zero_of_abs_gt hp hA hf₀ hg₀ hs hy) ht hx).2

/-- Time derivative of `IsSpaceDerivWaveSolOn` vanishes outside `t + σ < |x|` for `t ∈ (0, T)`. -/
theorem IsSpaceDerivWaveSolOn.deriv_time_eq_zero_of_abs_gt {p A T σ : ℝ} {v : ℝ → ℝ → ℝ}
    {f₀ g₀ : ℝ → ℝ} (hp : 1 < p) (hA : 0 ≤ A) (hv : IsSpaceDerivWaveSolOn p A T v f₀ g₀)
    (hf₀ : ∀ y : ℝ, σ < |y| → f₀ y = 0) (hg₀ : ∀ y : ℝ, σ < |y| → g₀ y = 0)
    {x t : ℝ} (ht : t ∈ Set.Ioo 0 T) (hx : t + σ < |x|) : deriv (v x) t = 0 :=
  (deriv_time_eq_zero_of_vanish (fun _ _ hs hy ↦ hv.eq_zero_of_abs_gt hp hA hf₀ hg₀ hs hy) ht hx).1

/-- **Finite propagation speed for `IsSpaceDerivWaveSolOnIcc`** on the closed interval `[0, T]`. -/
theorem IsSpaceDerivWaveSolOnIcc.eq_zero_of_abs_gt {p A T σ : ℝ} {v : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hp : 1 < p) (hA : 0 ≤ A) (hv : IsSpaceDerivWaveSolOnIcc p A T v f₀ g₀)
    (hf₀ : ∀ y : ℝ, σ < |y| → f₀ y = 0) (hg₀ : ∀ y : ℝ, σ < |y| → g₀ y = 0)
    {x t : ℝ} (ht : t ∈ Set.Icc 0 T) (hx : t + σ < |x|) : v x t = 0 := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rcases eq_or_lt_of_le ht.1 with h0 | hpos
    · rw [← h0, hv.initial_pos x]; exact hf₀ x (by simpa [← h0] using hx)
    · exact eq_zero_at_right_endpoint hv.1
        (fun _ hs hsx ↦ hv.to_Ico.eq_zero_of_abs_gt hp hA hf₀ hg₀ hs hsx) ht hpos rfl hx
  · exact hv.to_Ico.eq_zero_of_abs_gt hp hA hf₀ hg₀ ⟨ht.1, hlt⟩ hx

/-- **Finite propagation speed for `IsTimeDerivWaveSolOn`**: if `p > 1`, `A ≥ 0`, and initial data
`f₀, g₀` vanish for `|x| > σ`, then `v x t = 0` whenever `t ∈ [0, T)` and `t + σ < |x|`. -/
theorem IsTimeDerivWaveSolOn.eq_zero_of_abs_gt {p A T σ : ℝ} {v : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hp : 1 < p) (hA : 0 ≤ A) (hv : IsTimeDerivWaveSolOn p A T v f₀ g₀)
    (hf₀ : ∀ y : ℝ, σ < |y| → f₀ y = 0) (hg₀ : ∀ y : ℝ, σ < |y| → g₀ y = 0)
    {x t : ℝ} (ht : t ∈ Set.Ico 0 T) (hx : t + σ < |x|) : v x t = 0 := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [hv.initial_pos x]; exact hf₀ x (by simpa using hx)
  · obtain ⟨hlam, hbase⟩ := cone_base_setup ht_pos hx
    set lam : ℝ := 1 + (|x| - t - σ) / (2 * t)
    set rect := Icc (x - lam * t) (x + lam * t) ×ˢ Icc 0 t
    have hrect_Ico : rect ⊆ Set.univ ×ˢ Set.Ico 0 T :=
      Set.prod_mono (subset_univ _) fun τ hτ ↦ ⟨hτ.1, hτ.2.trans_lt ht.2⟩
    have hrect_Ioo : Icc (x - lam * t) (x + lam * t) ×ˢ Ioo 0 t ⊆ Set.univ ×ˢ Set.Ioo 0 T :=
      Set.prod_mono (subset_univ _) (Set.Ioo_subset_Ioo_right ht.2.le)
    have hrect_Ioo' := hrect_Ioo.trans (Set.prod_mono le_rfl Set.Ioo_subset_Ico_self)
    obtain ⟨hvx_cont, hvt_cont⟩ := continuousOn_vxWithin_vtWithin hv.1
    obtain ⟨hstrip, _, hvtt_cont, hvxt_cont⟩ := open_strip_derivs hv.1
    let e : ℝ → ℝ → ℝ := fun y τ ↦
      timeEnergyPot A p (vtWithin v T y τ) + (1 / 2 : ℝ) * vxWithin v T y τ ^ 2
    let f : ℝ → ℝ → ℝ := fun y τ ↦ -vxWithin v T y τ * vtWithin v T y τ
    let et : ℝ → ℝ → ℝ := fun y τ ↦
      (vtWithin v T y τ - A * |vtWithin v T y τ| ^ p) * vttAt v y τ +
        vxWithin v T y τ * vxtAt v y τ
    have hp_pos : 0 < p := zero_lt_one.trans hp
    have he_cont : ContinuousOn (Function.uncurry e) rect := by
      have hvt_r := hvt_cont.mono hrect_Ico
      have hpot : ContinuousOn (fun q : ℝ × ℝ ↦ timeEnergyPot A p (vtWithin v T q.1 q.2)) rect := by
        simp_rw [timeEnergyPot_apply]
        exact ((hvt_r.pow 2).div_const 2).sub
          (continuousOn_const.mul (hvt_r.mul ((hvt_r.abs).rpow_const fun _ _ ↦ Or.inr hp_pos.le)))
      exact hpot.add (continuousOn_const.mul ((hvx_cont.mono hrect_Ico).pow 2))
    have het_cont : ContinuousOn (Function.uncurry et)
        (Icc (x - lam * t) (x + lam * t) ×ˢ Ioo 0 t) := by
      have hvt_r := hvt_cont.mono hrect_Ioo'
      have hcoef : ContinuousOn
          (fun q : ℝ × ℝ ↦ vtWithin v T q.1 q.2 - A * |vtWithin v T q.1 q.2| ^ p)
          (Icc (x - lam * t) (x + lam * t) ×ˢ Ioo 0 t) :=
        hvt_r.sub (continuousOn_const.mul ((hvt_r.abs).rpow_const fun _ _ ↦ Or.inr hp_pos.le))
      exact (hcoef.mul (hvtt_cont.mono hrect_Ioo)).add
        ((hvx_cont.mono hrect_Ioo').mul (hvxt_cont.mono hrect_Ioo))
    refine cone_vanishing_of_c2_energy_flux hv.1 hv.initial_pos hv.initial_vel
      hf₀ hg₀ ht_pos ht.2 hlam hbase e f et he_cont het_cont ?_ ?_
      (fun y _ τ _ hvx0 hvt0 ↦ by simp [e, hvx0, hvt0]) ?_
    · intro y _ τ hτ
      obtain ⟨_, _, _, hvx_s, _, hvt_s, _, _⟩ := hstrip y τ ⟨hτ.1, hτ.2.trans ht.2⟩
      exact (((hasDerivAt_timeEnergyPot (A := A) hp (vtWithin v T y τ)).comp τ hvt_s).add
        (((hasDerivAt_pow 2 (vxWithin v T y τ)).comp τ hvx_s).const_mul (1 / 2 : ℝ))).congr_deriv
        (by dsimp [et]; ring)
    · intro y _ τ hτ
      have hτT : τ ∈ Set.Ioo 0 T := ⟨hτ.1, hτ.2.trans ht.2⟩
      obtain ⟨_, hvt_eq, hvx_y, _, hvt_y, _, hvxx_eq, hvtt_eq⟩ := hstrip y τ hτT
      refine (hvx_y.neg.mul hvt_y).congr_deriv ?_
      have hpde := hv.pde hτT y; rw [← hvtt_eq, ← hvxx_eq, ← hvt_eq] at hpde
      have hvxx_sub : vxxAt v y τ =
          vttAt v y τ - A * |vtWithin v T y τ| ^ (p - 2) * vtWithin v T y τ * vttAt v y τ := by
        linarith [hpde]
      have hvxx_mul : vxxAt v y τ * vtWithin v T y τ =
          (vtWithin v T y τ - A * |vtWithin v T y τ| ^ p) * vttAt v y τ := by
        rw [hvxx_sub]
        linear_combination -vttAt v y τ * (sub_mul_abs_rpow_eq A hp_pos (vtWithin v T y τ))
      dsimp [et]; linarith [hvxx_mul]
    · obtain ⟨δ, hδ_pos, hδ⟩ := exists_delta_energy_flux hp hA hlam
      exact ⟨δ, hδ_pos, fun y _ τ _ hy1 hy2 ↦ (hδ (vtWithin v T y τ) (vxWithin v T y τ) hy1 hy2).2⟩

/-- Spatial derivative of `IsTimeDerivWaveSolOn` vanishes outside `t + σ < |x|`. -/
theorem IsTimeDerivWaveSolOn.deriv_space_eq_zero_of_abs_gt {p A T σ : ℝ} {v : ℝ → ℝ → ℝ}
    {f₀ g₀ : ℝ → ℝ} (hp : 1 < p) (hA : 0 ≤ A) (hv : IsTimeDerivWaveSolOn p A T v f₀ g₀)
    (hf₀ : ∀ y : ℝ, σ < |y| → f₀ y = 0) (hg₀ : ∀ y : ℝ, σ < |y| → g₀ y = 0)
    {x t : ℝ} (ht : t ∈ Set.Ico 0 T) (hx : t + σ < |x|) : deriv (fun y ↦ v y t) x = 0 :=
  (deriv_space_eq_zero_of_vanish (fun _ _ hs hy ↦ hv.eq_zero_of_abs_gt hp hA hf₀ hg₀ hs hy) ht hx).1

/-- Second spatial derivative of `IsTimeDerivWaveSolOn` vanishes outside `t + σ < |x|`. -/
theorem IsTimeDerivWaveSolOn.deriv_deriv_space_eq_zero_of_abs_gt {p A T σ : ℝ} {v : ℝ → ℝ → ℝ}
    {f₀ g₀ : ℝ → ℝ} (hp : 1 < p) (hA : 0 ≤ A) (hv : IsTimeDerivWaveSolOn p A T v f₀ g₀)
    (hf₀ : ∀ y : ℝ, σ < |y| → f₀ y = 0) (hg₀ : ∀ y : ℝ, σ < |y| → g₀ y = 0)
    {x t : ℝ} (ht : t ∈ Set.Ico 0 T) (hx : t + σ < |x|) : deriv (deriv (fun y ↦ v y t)) x = 0 :=
  (deriv_space_eq_zero_of_vanish (fun _ _ hs hy ↦ hv.eq_zero_of_abs_gt hp hA hf₀ hg₀ hs hy) ht hx).2

/-- Time derivative of `IsTimeDerivWaveSolOn` vanishes outside `t + σ < |x|` for `t ∈ (0, T)`. -/
theorem IsTimeDerivWaveSolOn.deriv_time_eq_zero_of_abs_gt {p A T σ : ℝ} {v : ℝ → ℝ → ℝ}
    {f₀ g₀ : ℝ → ℝ} (hp : 1 < p) (hA : 0 ≤ A) (hv : IsTimeDerivWaveSolOn p A T v f₀ g₀)
    (hf₀ : ∀ y : ℝ, σ < |y| → f₀ y = 0) (hg₀ : ∀ y : ℝ, σ < |y| → g₀ y = 0)
    {x t : ℝ} (ht : t ∈ Set.Ioo 0 T) (hx : t + σ < |x|) : deriv (v x) t = 0 :=
  (deriv_time_eq_zero_of_vanish (fun _ _ hs hy ↦ hv.eq_zero_of_abs_gt hp hA hf₀ hg₀ hs hy) ht hx).1

/-- **Finite propagation speed for `IsTimeDerivWaveSolOnIcc`** on the closed interval `[0, T]`. -/
theorem IsTimeDerivWaveSolOnIcc.eq_zero_of_abs_gt {p A T σ : ℝ} {v : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hp : 1 < p) (hA : 0 ≤ A) (hv : IsTimeDerivWaveSolOnIcc p A T v f₀ g₀)
    (hf₀ : ∀ y : ℝ, σ < |y| → f₀ y = 0) (hg₀ : ∀ y : ℝ, σ < |y| → g₀ y = 0)
    {x t : ℝ} (ht : t ∈ Set.Icc 0 T) (hx : t + σ < |x|) : v x t = 0 := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rcases eq_or_lt_of_le ht.1 with h0 | hpos
    · rw [← h0, hv.initial_pos x]; exact hf₀ x (by simpa [← h0] using hx)
    · exact eq_zero_at_right_endpoint hv.1
        (fun _ hs hsx ↦ hv.to_Ico.eq_zero_of_abs_gt hp hA hf₀ hg₀ hs hsx) ht hpos rfl hx
  · exact hv.to_Ico.eq_zero_of_abs_gt hp hA hf₀ hg₀ ⟨ht.1, hlt⟩ hx

end FinitePropagationSpeed

/-! ### 4. Smooth Benchmarks and Compactly Supported Bump Initial Data -/

section WitnessesAndBump

/-- Topological support in `Metric.closedBall 0 σ` holds iff `f` vanishes outside `[-σ, σ]`. -/
theorem tsupport_subset_closedBall_iff (f : ℝ → ℝ) (σ : ℝ) :
    tsupport f ⊆ Metric.closedBall 0 σ ↔ ∀ x : ℝ, σ < |x| → f x = 0 :=
  ⟨fun h x hx ↦ Function.notMem_support.mp fun hs ↦
      (by have hmem := h (subset_tsupport f hs)
          rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem; linarith : False),
    fun h ↦ closure_minimal (fun x hx ↦ by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; by_contra! hgt; exact hx (h x hgt))
      Metric.isClosed_closedBall⟩

/-- Spatial slice support bound for `IsSpaceDerivWaveSolOn` on `[0, T)`. -/
theorem IsSpaceDerivWaveSolOn.tsupport_subset_closedBall {p A T σ : ℝ} {v : ℝ → ℝ → ℝ}
    {f₀ g₀ : ℝ → ℝ} (hp : 1 < p) (hA : 0 ≤ A) (hv : IsSpaceDerivWaveSolOn p A T v f₀ g₀)
    (hf₀ : tsupport f₀ ⊆ Metric.closedBall 0 σ) (hg₀ : tsupport g₀ ⊆ Metric.closedBall 0 σ)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    tsupport (fun x ↦ v x t) ⊆ Metric.closedBall 0 (t + σ) :=
  (tsupport_subset_closedBall_iff _ _).mpr fun _ hx ↦
    hv.eq_zero_of_abs_gt hp hA ((tsupport_subset_closedBall_iff f₀ σ).mp hf₀)
      ((tsupport_subset_closedBall_iff g₀ σ).mp hg₀) ht hx

/-- Spatial slice support bound for `IsTimeDerivWaveSolOn` on `[0, T)`. -/
theorem IsTimeDerivWaveSolOn.tsupport_subset_closedBall {p A T σ : ℝ} {v : ℝ → ℝ → ℝ}
    {f₀ g₀ : ℝ → ℝ} (hp : 1 < p) (hA : 0 ≤ A) (hv : IsTimeDerivWaveSolOn p A T v f₀ g₀)
    (hf₀ : tsupport f₀ ⊆ Metric.closedBall 0 σ) (hg₀ : tsupport g₀ ⊆ Metric.closedBall 0 σ)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    tsupport (fun x ↦ v x t) ⊆ Metric.closedBall 0 (t + σ) :=
  (tsupport_subset_closedBall_iff _ _).mpr fun _ hx ↦
    hv.eq_zero_of_abs_gt hp hA ((tsupport_subset_closedBall_iff f₀ σ).mp hf₀)
      ((tsupport_subset_closedBall_iff g₀ σ).mp hg₀) ht hx

/-- Explicit quadratic-quartic benchmark solution
`v(x, t) = x^2 / 2 + t^2 / 2 + (A / 2) * x * t^2 + (A^2 / 24) * t^4` of the space-derivative
quasilinear wave equation at `p = 2`. -/
def spaceDerivWaveBenchmark (A x t : ℝ) : ℝ :=
  x ^ 2 / 2 + t ^ 2 / 2 + (A / 2) * x * t ^ 2 + (A ^ 2 / 24) * t ^ 4

/-- Definitional unfolding of `spaceDerivWaveBenchmark`. -/
theorem spaceDerivWaveBenchmark_def (A x t : ℝ) :
    spaceDerivWaveBenchmark A x t =
      x ^ 2 / 2 + t ^ 2 / 2 + (A / 2) * x * t ^ 2 + (A ^ 2 / 24) * t ^ 4 := rfl

/-- Spatial derivative of `spaceDerivWaveBenchmark`. -/
theorem deriv_space_spaceDerivWaveBenchmark (A x t : ℝ) :
    deriv (fun y ↦ spaceDerivWaveBenchmark A y t) x = x + (A / 2) * t ^ 2 :=
  ((((((hasDerivAt_half_sq x).add_const (t ^ 2 / 2)).add
    (((hasDerivAt_id x).const_mul (A / 2)).mul_const (t ^ 2))).add_const
      ((A ^ 2 / 24) * t ^ 4)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring) :
    HasDerivAt (fun y ↦ spaceDerivWaveBenchmark A y t) (x + (A / 2) * t ^ 2) x).deriv

/-- Second spatial derivative of `spaceDerivWaveBenchmark` is identically `1`. -/
theorem deriv_deriv_space_spaceDerivWaveBenchmark (A x t : ℝ) :
    deriv (deriv (fun y ↦ spaceDerivWaveBenchmark A y t)) x = 1 := by
  rw [show (deriv fun y ↦ spaceDerivWaveBenchmark A y t) = fun y ↦ y + (A / 2) * t ^ 2 from
    funext fun y ↦ deriv_space_spaceDerivWaveBenchmark A y t]
  exact ((hasDerivAt_id x).add_const _).deriv

/-- Verification that `spaceDerivWaveBenchmark A` is an `IsSpaceDerivWaveSolOn` solution for
`p = 2` and every `A, T : ℝ`. -/
theorem isSpaceDerivWaveSolOn_benchmark (A T : ℝ) :
    IsSpaceDerivWaveSolOn 2 A T (spaceDerivWaveBenchmark A)
      (fun x ↦ x ^ 2 / 2) (fun _ ↦ 0) := by
  have hcd : ContDiff ℝ 2 (Function.uncurry (spaceDerivWaveBenchmark A)) := by
    change ContDiff ℝ 2 fun q : ℝ × ℝ ↦
      q.1 ^ 2 / 2 + q.2 ^ 2 / 2 + (A / 2) * q.1 * q.2 ^ 2 + (A ^ 2 / 24) * q.2 ^ 4
    fun_prop
  have hdt1 (x s : ℝ) : HasDerivAt (spaceDerivWaveBenchmark A x)
      (s + A * x * s + (A ^ 2 / 6) * s ^ 3) s :=
    ((((((hasDerivAt_half_sq s).const_add (x ^ 2 / 2)).add
      ((hasDerivAt_pow 2 s).const_mul ((A / 2) * x))).add
        ((hasDerivAt_pow 4 s).const_mul (A ^ 2 / 24))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [spaceDerivWaveBenchmark, mul_assoc])).congr_deriv
        (by ring))
  refine ⟨hcd.contDiffOn, fun t _ x ↦ ?_, fun x ↦ by simp [spaceDerivWaveBenchmark],
    fun x ↦ ((hdt1 x 0).congr_deriv (by ring)).hasDerivWithinAt.derivWithin
      (uniqueDiffWithinAt_Ici 0)⟩
  have hdt2 : HasDerivAt (fun s ↦ s + A * x * s + (A ^ 2 / 6) * s ^ 3)
      (1 + A * x + (A ^ 2 / 2) * t ^ 2) t :=
    (((hasDerivAt_id t).add ((hasDerivAt_id t).const_mul (A * x))).add
      ((hasDerivAt_pow 3 t).const_mul (A ^ 2 / 6))).congr_deriv (by ring)
  rw [show deriv (spaceDerivWaveBenchmark A x) = _ from funext fun s ↦ (hdt1 x s).deriv, hdt2.deriv,
    deriv_deriv_space_spaceDerivWaveBenchmark, deriv_space_spaceDerivWaveBenchmark]
  norm_num; ring

/-- Explicit benchmark solution
`v(x, t) = t^2 / 2 + x^2 / 2 - (A / 2) * t * x^2 + (A^2 / 24) * x^4` for `p = 2`. -/
def timeDerivWaveBenchmark (A x t : ℝ) : ℝ :=
  t ^ 2 / 2 + x ^ 2 / 2 - (A / 2) * t * x ^ 2 + (A ^ 2 / 24) * x ^ 4

/-- Definitional unfolding of `timeDerivWaveBenchmark`. -/
theorem timeDerivWaveBenchmark_def (A x t : ℝ) :
    timeDerivWaveBenchmark A x t =
      t ^ 2 / 2 + x ^ 2 / 2 - (A / 2) * t * x ^ 2 + (A ^ 2 / 24) * x ^ 4 := rfl

/-- Temporal derivative of `timeDerivWaveBenchmark`. -/
theorem deriv_time_timeDerivWaveBenchmark (A x t : ℝ) :
    deriv (timeDerivWaveBenchmark A x) t = t - (A / 2) * x ^ 2 :=
  ((((((hasDerivAt_half_sq t).add_const (x ^ 2 / 2)).sub
    (((hasDerivAt_id t).const_mul (A / 2)).mul_const (x ^ 2))).add_const
      ((A ^ 2 / 24) * x ^ 4)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring) :
    HasDerivAt (timeDerivWaveBenchmark A x) (t - (A / 2) * x ^ 2) t).deriv

/-- Second temporal derivative of `timeDerivWaveBenchmark` is identically `1`. -/
theorem deriv_deriv_time_timeDerivWaveBenchmark (A x t : ℝ) :
    deriv (fun s ↦ deriv (timeDerivWaveBenchmark A x) s) t = 1 := by
  rw [show deriv (timeDerivWaveBenchmark A x) = fun s ↦ s - (A / 2) * x ^ 2 from
    funext fun s ↦ deriv_time_timeDerivWaveBenchmark A x s]
  exact ((hasDerivAt_id t).sub_const _).deriv

/-- Verification that `timeDerivWaveBenchmark A` is an `IsTimeDerivWaveSolOn` solution for
`p = 2` and every `A, T : ℝ`. -/
theorem isTimeDerivWaveSolOn_benchmark (A T : ℝ) :
    IsTimeDerivWaveSolOn 2 A T (timeDerivWaveBenchmark A)
      (fun x ↦ x ^ 2 / 2 + (A ^ 2 / 24) * x ^ 4) (fun x ↦ -(A / 2) * x ^ 2) := by
  have hcd : ContDiff ℝ 2 (Function.uncurry (timeDerivWaveBenchmark A)) := by
    change ContDiff ℝ 2 fun q : ℝ × ℝ ↦
      q.2 ^ 2 / 2 + q.1 ^ 2 / 2 - (A / 2) * q.2 * q.1 ^ 2 + (A ^ 2 / 24) * q.1 ^ 4
    fun_prop
  refine ⟨hcd.contDiffOn, fun t _ x ↦ ?_, fun x ↦ by simp [timeDerivWaveBenchmark], fun x ↦ ?_⟩
  · have hdx1 (y : ℝ) : HasDerivAt (fun z ↦ timeDerivWaveBenchmark A z t)
        (y - A * t * y + (A ^ 2 / 6) * y ^ 3) y :=
      ((((((hasDerivAt_half_sq y).const_add (t ^ 2 / 2)).sub
        ((hasDerivAt_pow 2 y).const_mul ((A / 2) * t))).add
          ((hasDerivAt_pow 4 y).const_mul (A ^ 2 / 24))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by simp [timeDerivWaveBenchmark, mul_assoc])).congr_deriv
          (by ring))
    have hdx2 : HasDerivAt (fun y ↦ y - A * t * y + (A ^ 2 / 6) * y ^ 3)
        (1 - A * t + (A ^ 2 / 2) * x ^ 2) x :=
      (((hasDerivAt_id x).sub ((hasDerivAt_id x).const_mul (A * t))).add
        ((hasDerivAt_pow 3 x).const_mul (A ^ 2 / 6))).congr_deriv (by ring)
    rw [deriv_deriv_time_timeDerivWaveBenchmark,
      show (deriv fun z ↦ timeDerivWaveBenchmark A z t) = _ from funext fun y ↦ (hdx1 y).deriv,
      hdx2.deriv, deriv_time_timeDerivWaveBenchmark]
    norm_num; ring
  · have hdiff : DifferentiableAt ℝ (timeDerivWaveBenchmark A x) 0 :=
      (hcd.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num) 0
    simpa [deriv_time_timeDerivWaveBenchmark] using
      hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)

/-- Unit smooth bump data centered at `0` with inner radius `1 / 2` and outer radius `1`. -/
def unitBump : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- Inner radius of `unitBump` is `1 / 2`. -/
@[simp] theorem unitBump_rIn : unitBump.rIn = 1 / 2 := rfl

/-- Outer radius of `unitBump` is `1`. -/
@[simp] theorem unitBump_rOut : unitBump.rOut = 1 := rfl

/-- Compactly supported smooth scalar initial profile obtained by coercing `unitBump`. -/
def unitBumpData (x : ℝ) : ℝ := unitBump x

/-- Definitional unfolding of `unitBumpData`. -/
theorem unitBumpData_def (x : ℝ) : unitBumpData x = unitBump x := rfl

/-- `unitBumpData` is `C^n` for every `n : ℕ∞`. -/
theorem contDiff_unitBumpData (n : ℕ∞) : ContDiff ℝ n unitBumpData := unitBump.contDiff

/-- `unitBumpData` is `C^2`. -/
theorem contDiff_two_unitBumpData : ContDiff ℝ 2 unitBumpData := unitBump.contDiff

/-- `unitBumpData` is `C^1`. -/
theorem contDiff_one_unitBumpData : ContDiff ℝ 1 unitBumpData := unitBump.contDiff

/-- `unitBumpData` is `C^∞`. -/
theorem contDiff_infty_unitBumpData : ContDiff ℝ ∞ unitBumpData := unitBump.contDiff

/-- `unitBumpData` is everywhere nonnegative. -/
theorem unitBumpData_nonneg (x : ℝ) : 0 ≤ unitBumpData x := unitBump.nonneg

/-- `unitBumpData 0 = 1`. -/
@[simp] theorem unitBumpData_zero : unitBumpData 0 = 1 :=
  unitBump.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))

/-- `unitBumpData 0 ≠ 0`. -/
theorem unitBumpData_zero_ne_zero : unitBumpData 0 ≠ 0 := by simp

/-- For any `σ ≥ 1`, `unitBumpData x = 0` whenever `σ < |x|`. -/
theorem unitBumpData_eq_zero_of_abs_gt {σ x : ℝ} (hσ : 1 ≤ σ) (hx : σ < |x|) : unitBumpData x = 0 :=
  unitBump.zero_of_le_dist (by simpa [Real.dist_eq] using hσ.trans hx.le)

/-- For any `σ ≥ 1`, the topological support of `unitBumpData` lies in `Metric.closedBall 0 σ`. -/
theorem tsupport_unitBumpData_subset_closedBall {σ : ℝ} (hσ : 1 ≤ σ) :
    tsupport unitBumpData ⊆ Metric.closedBall 0 σ :=
  (tsupport_subset_closedBall_iff _ _).mpr fun _ hx ↦ unitBumpData_eq_zero_of_abs_gt hσ hx

end WitnessesAndBump

end Papers.arxiv_2404_06274
