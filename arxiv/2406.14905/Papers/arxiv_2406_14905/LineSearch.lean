module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Morteza Maleknia, Majid Soleimani-damaneh,
   "An effective subgradient algorithm via Mifflin's line search for nonsmooth nonconvex
   multiobjective optimization", arXiv:2406.14905, https://arxiv.org/abs/2406.14905. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14905.DescentDirection
public import Papers.arxiv_2406_14905.Semismoothness

/-!
# Mifflin-Type Effective Subgradient Line Search (`FES`) and Finite Termination

Two-endpoint interval-contracting line search (`FES`) computing
$\xi \in \partial_\varepsilon f_i(x)$ with $\langle \xi, d \rangle \ge -c \|\xi^*\|$ along
$d = -\xi^* / \|\xi^*\|$, its contraction invariants, common limit $t^* \in [0, \varepsilon]$,
infinite upper-endpoint updates, and finite termination for weakly upper semismooth objectives.

## Main declarations
- `fesBounds`, `fesLower`, `fesUpper`, `IsFesSequence`, `fesSteps`, `fesSubgrads`,
  `fesMidpointSteps`, `fesCanonicalSubgrads`, `isFesSequence_fesSteps`,
  `isFesSequence_fesMidpointSteps`, `exists_isFesSequence`.
- `fesDecreaseSet`, `fesUpperUpdateSet`, `fes_mem_endpoints`, `fes_bounds_invariants`,
  `fes_step_mem_Ioo`, `fes_subgrad_mem_goldsteinOpenSubdiff`, `fes_interval_contract`,
  `mem_fesUpperUpdateSet_iff_gt`, `exists_tendsto_fes_limit`, `infinite_fesUpperUpdateSet`,
  `infinite_fesUpperUpdateSet_of_mem_lbls`, `fes_terminates`, `fes_terminates_of_mem_lbls`,
  `fes`, `fes_spec`, `fes_spec_of_mem_lbls`.

## Source correspondence
Anchored to `Paper4.tex` (`arXiv:2406.14905`): Section 3,
Algorithm 2 (`\label{Line-Search}`, `FES`, lines 296–329), Lemma 3.3 (`\label{L2}`,
`\eqref{L2-1}`–`\eqref{L2-3}`, lines 341–383), Theorem 3.4 (`\label{T1}`,
`\eqref{T1-1}`–`\eqref{T1-5}`, lines 386–416), and midpoint step rule in Section 6 (line 669).

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2406_14905

open Filter Set VariationalAnalysis
open scoped Topology InnerProductSpace

variable {n : ℕ}

/-! ### Interval Recursion and `FES` Execution Sequences -/

/-- Recursive bracketing interval $(t_s^l, t_s^u)$ maintained by `FES`. -/
noncomputable def fesBounds (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x ξStar : EuclideanSpace ℝ (Fin n)) (β ε : ℝ) (t : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, ε)
  | s + 1 => @ite _ (g (x + t s • normalizedSearchDir ξStar) - g x ≤ -β * t s * ‖ξStar‖)
      (Classical.propDecidable _)
      (t s, (fesBounds g x ξStar β ε t s).2) ((fesBounds g x ξStar β ε t s).1, t s)
/-- Lower bracketing endpoint $t_s^l$ of `FES`. -/
noncomputable def fesLower (g : EuclideanSpace ℝ (Fin n) → ℝ) (x ξStar : EuclideanSpace ℝ (Fin n))
    (β ε : ℝ) (t : ℕ → ℝ) (s : ℕ) : ℝ := (fesBounds g x ξStar β ε t s).1
/-- Upper bracketing endpoint $t_s^u$ of `FES`. -/
noncomputable def fesUpper (g : EuclideanSpace ℝ (Fin n) → ℝ) (x ξStar : EuclideanSpace ℝ (Fin n))
    (β ε : ℝ) (t : ℕ → ℝ) (s : ℕ) : ℝ := (fesBounds g x ξStar β ε t s).2
/-- Definitional unfolding of `fesLower`. -/
theorem fesLower_def (g : EuclideanSpace ℝ (Fin n) → ℝ) (x ξStar : EuclideanSpace ℝ (Fin n))
    (β ε : ℝ) (t : ℕ → ℝ) (s : ℕ) :
    fesLower g x ξStar β ε t s = (fesBounds g x ξStar β ε t s).1 := by rfl
/-- Definitional unfolding of `fesUpper`. -/
theorem fesUpper_def (g : EuclideanSpace ℝ (Fin n) → ℝ) (x ξStar : EuclideanSpace ℝ (Fin n))
    (β ε : ℝ) (t : ℕ → ℝ) (s : ℕ) :
    fesUpper g x ξStar β ε t s = (fesBounds g x ξStar β ε t s).2 := by rfl
/-- Initial lower endpoint $t_0^l = 0$. -/
@[simp] theorem fesLower_zero (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x ξStar : EuclideanSpace ℝ (Fin n)) (β ε : ℝ) (t : ℕ → ℝ) :
    fesLower g x ξStar β ε t 0 = 0 := by rfl
/-- Initial upper endpoint $t_0^u = \varepsilon$. -/
@[simp] theorem fesUpper_zero (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x ξStar : EuclideanSpace ℝ (Fin n)) (β ε : ℝ) (t : ℕ → ℝ) :
    fesUpper g x ξStar β ε t 0 = ε := by rfl
/-- When Armijo decrease holds at $t_s$, the lower endpoint updates to $t_{s+1}^l = t_s$. -/
theorem fesLower_succ_of_le {g : EuclideanSpace ℝ (Fin n) → ℝ} {x ξStar : EuclideanSpace ℝ (Fin n)}
    {β ε : ℝ} {t : ℕ → ℝ} {s : ℕ}
    (h : g (x + t s • normalizedSearchDir ξStar) - g x ≤ -β * t s * ‖ξStar‖) :
    fesLower g x ξStar β ε t (s + 1) = t s := by rw [fesLower_def, fesBounds]; split_ifs; rfl
/-- When Armijo decrease holds at $t_s$, the upper endpoint stays $t_{s+1}^u = t_s^u$. -/
theorem fesUpper_succ_of_le {g : EuclideanSpace ℝ (Fin n) → ℝ} {x ξStar : EuclideanSpace ℝ (Fin n)}
    {β ε : ℝ} {t : ℕ → ℝ} {s : ℕ}
    (h : g (x + t s • normalizedSearchDir ξStar) - g x ≤ -β * t s * ‖ξStar‖) :
    fesUpper g x ξStar β ε t (s + 1) = fesUpper g x ξStar β ε t s := by
  rw [fesUpper_def, fesUpper_def, fesBounds]; split_ifs; rfl
/-- When Armijo decrease fails at $t_s$, the lower endpoint stays $t_{s+1}^l = t_s^l$. -/
theorem fesLower_succ_of_gt {g : EuclideanSpace ℝ (Fin n) → ℝ} {x ξStar : EuclideanSpace ℝ (Fin n)}
    {β ε : ℝ} {t : ℕ → ℝ} {s : ℕ}
    (h : -β * t s * ‖ξStar‖ < g (x + t s • normalizedSearchDir ξStar) - g x) :
    fesLower g x ξStar β ε t (s + 1) = fesLower g x ξStar β ε t s := by
  rw [fesLower_def, fesLower_def, fesBounds]
  split_ifs with hle <;> [exact (not_lt_of_ge hle h).elim; rfl]
/-- When Armijo decrease fails at $t_s$, the upper endpoint updates to $t_{s+1}^u = t_s$. -/
theorem fesUpper_succ_of_gt {g : EuclideanSpace ℝ (Fin n) → ℝ} {x ξStar : EuclideanSpace ℝ (Fin n)}
    {β ε : ℝ} {t : ℕ → ℝ} {s : ℕ}
    (h : -β * t s * ‖ξStar‖ < g (x + t s • normalizedSearchDir ξStar) - g x) :
    fesUpper g x ξStar β ε t (s + 1) = t s := by
  rw [fesUpper_def, fesBounds]; split_ifs with hle <;> [exact (not_lt_of_ge hle h).elim; rfl]

/-- Execution-sequence predicate for `FES` with initial step $\bar t$, contraction parameter
$\eta$, and Clarke subgradients $\xi_s \in \partial g(x + t_s d)$. -/
def IsFesSequence (g : EuclideanSpace ℝ (Fin n) → ℝ) (x ξStar : EuclideanSpace ℝ (Fin n))
    (ε β tBar η : ℝ) (t : ℕ → ℝ) (ξ : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  t 0 = tBar ∧ (∀ s, t (s + 1) ∈ Set.Icc
      (fesLower g x ξStar β ε t (s + 1) +
        η * (fesUpper g x ξStar β ε t (s + 1) - fesLower g x ξStar β ε t (s + 1)))
      (fesUpper g x ξStar β ε t (s + 1) -
        η * (fesUpper g x ξStar β ε t (s + 1) - fesLower g x ξStar β ε t (s + 1)))) ∧
    (∀ s, ξ s ∈ clarkeGradSubdiff g (x + t s • normalizedSearchDir ξStar))
/-- Definitional unfolding of `IsFesSequence`. -/
theorem isFesSequence_def (g : EuclideanSpace ℝ (Fin n) → ℝ) (x ξStar : EuclideanSpace ℝ (Fin n))
    (ε β tBar η : ℝ) (t : ℕ → ℝ) (ξ : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsFesSequence g x ξStar ε β tBar η t ξ = (t 0 = tBar ∧ (∀ s, t (s + 1) ∈ Set.Icc
        (fesLower g x ξStar β ε t (s + 1) +
          η * (fesUpper g x ξStar β ε t (s + 1) - fesLower g x ξStar β ε t (s + 1)))
        (fesUpper g x ξStar β ε t (s + 1) -
          η * (fesUpper g x ξStar β ε t (s + 1) - fesLower g x ξStar β ε t (s + 1)))) ∧
      (∀ s, ξ s ∈ clarkeGradSubdiff g (x + t s • normalizedSearchDir ξStar))) := by rfl
/-- Logical characterization of `IsFesSequence`. -/
@[simp, grind =] theorem isFesSequence_iff {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x ξStar : EuclideanSpace ℝ (Fin n)} {ε β tBar η : ℝ}
    {t : ℕ → ℝ} {ξ : ℕ → EuclideanSpace ℝ (Fin n)} :
    IsFesSequence g x ξStar ε β tBar η t ξ ↔ t 0 = tBar ∧ (∀ s, t (s + 1) ∈ Set.Icc
        (fesLower g x ξStar β ε t (s + 1) +
          η * (fesUpper g x ξStar β ε t (s + 1) - fesLower g x ξStar β ε t (s + 1)))
        (fesUpper g x ξStar β ε t (s + 1) -
          η * (fesUpper g x ξStar β ε t (s + 1) - fesLower g x ξStar β ε t (s + 1)))) ∧
      (∀ s, ξ s ∈ clarkeGradSubdiff g (x + t s • normalizedSearchDir ξStar)) := Iff.rfl

private noncomputable def fesStepIter (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x ξStar : EuclideanSpace ℝ (Fin n)) (ε β tBar α : ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => (tBar, 0, ε)
  | s + 1 =>
      let q := fesStepIter g x ξStar ε β tBar α s
      let b : ℝ × ℝ := @ite _ (g (x + q.1 • normalizedSearchDir ξStar) - g x ≤ -β * q.1 * ‖ξStar‖)
        (Classical.propDecidable _) (q.1, q.2.2) (q.2.1, q.1)
      (b.1 + α * (b.2 - b.1), b)
/-- Concrete `FES` step sequence $t_{s+1} = t_{s+1}^l + \alpha (t_{s+1}^u - t_{s+1}^l)$. -/
noncomputable def fesSteps (g : EuclideanSpace ℝ (Fin n) → ℝ) (x ξStar : EuclideanSpace ℝ (Fin n))
    (ε β tBar α : ℝ) (s : ℕ) : ℝ := (fesStepIter g x ξStar ε β tBar α s).1
private lemma fesStepIter_snd_eq_fesBounds (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x ξStar : EuclideanSpace ℝ (Fin n)) (ε β tBar α : ℝ) (s : ℕ) :
    (fesStepIter g x ξStar ε β tBar α s).2 =
      fesBounds g x ξStar β ε (fesSteps g x ξStar ε β tBar α) s := by
  induction s <;> [rfl; (simp only [fesStepIter, fesBounds, fesSteps, *]; rfl)]
/-- Initial value of `fesSteps`. -/
@[simp] theorem fesSteps_zero (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x ξStar : EuclideanSpace ℝ (Fin n)) (ε β tBar α : ℝ) :
    fesSteps g x ξStar ε β tBar α 0 = tBar := by rfl
/-- Recurrence of `fesSteps`. -/
theorem fesSteps_succ (g : EuclideanSpace ℝ (Fin n) → ℝ) (x ξStar : EuclideanSpace ℝ (Fin n))
    (ε β tBar α : ℝ) (s : ℕ) :
    fesSteps g x ξStar ε β tBar α (s + 1) =
      fesLower g x ξStar β ε (fesSteps g x ξStar ε β tBar α) (s + 1) +
        α * (fesUpper g x ξStar β ε (fesSteps g x ξStar ε β tBar α) (s + 1) -
          fesLower g x ξStar β ε (fesSteps g x ξStar ε β tBar α) (s + 1)) := by
  rw [fesLower_def, fesUpper_def, ← fesStepIter_snd_eq_fesBounds g x ξStar ε β tBar α (s + 1)]; rfl

private noncomputable def chooseClarkeSubgrad (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  @dite _ (clarkeGradSubdiff g y).Nonempty (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)
private lemma chooseClarkeSubgrad_mem {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : LocallyLipschitz g) (y : EuclideanSpace ℝ (Fin n)) :
    chooseClarkeSubgrad g y ∈ clarkeGradSubdiff g y := by
  have hne := (locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hg y).nonempty_clarkeGradSubdiff
  rw [chooseClarkeSubgrad]; split_ifs; exact Classical.choose_spec _

/-- Concrete subgradient sequence choosing $\xi_s \in \partial g(x + t_s d)$ along `fesSteps`. -/
noncomputable def fesSubgrads (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x ξStar : EuclideanSpace ℝ (Fin n)) (ε β tBar α : ℝ) (s : ℕ) : EuclideanSpace ℝ (Fin n) :=
  chooseClarkeSubgrad g (x + fesSteps g x ξStar ε β tBar α s • normalizedSearchDir ξStar)

private lemma isFesSequence_fesSteps_of_mem_Icc {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : LocallyLipschitz g) (x ξStar : EuclideanSpace ℝ (Fin n)) {ε : ℝ} (β : ℝ) {tBar η α : ℝ}
    (htBar0 : 0 < tBar) (htBarε : tBar < ε) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hα : α ∈ Set.Icc η (1 - η)) :
    IsFesSequence g x ξStar ε β tBar η (fesSteps g x ξStar ε β tBar α)
      (fesSubgrads g x ξStar ε β tBar α) := by
  set t := fesSteps g x ξStar ε β tBar α
  have hord : ∀ s, fesLower g x ξStar β ε t s < t s ∧ t s < fesUpper g x ξStar β ε t s := fun s ↦ by
    induction s with
    | zero => simp [t, htBar0, htBarε]
    | succ s ih =>
      have hlu : fesLower g x ξStar β ε t (s + 1) < fesUpper g x ξStar β ε t (s + 1) := by
        rcases le_or_gt (g (x + t s • normalizedSearchDir ξStar) - g x) (-β * t s * ‖ξStar‖) with
          hle | hgt
        · rw [fesLower_succ_of_le hle, fesUpper_succ_of_le hle]; exact ih.2
        · rw [fesLower_succ_of_gt hgt, fesUpper_succ_of_gt hgt]; exact ih.1
      rw [show t (s + 1) = _ from fesSteps_succ g x ξStar ε β tBar α s]
      exact ⟨by nlinarith [hη.1, hα.1], by nlinarith [hη.1, hα.2]⟩
  refine ⟨rfl, fun s ↦ ?_, fun s ↦ chooseClarkeSubgrad_mem hg _⟩
  have hlt := (hord (s + 1)).1.trans (hord (s + 1)).2
  rw [show t (s + 1) = _ from fesSteps_succ g x ξStar ε β tBar α s]
  exact ⟨by nlinarith [hα.1], by nlinarith [hα.2]⟩

/-- For locally Lipschitz $g$, $0 < \bar t < \varepsilon$, and $\eta \in (0, 1/2)$, `(fesSteps ...,
fesSubgrads ...)` satisfies `IsFesSequence`. -/
theorem isFesSequence_fesSteps {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : LocallyLipschitz g)
    (x ξStar : EuclideanSpace ℝ (Fin n)) {ε : ℝ} (β : ℝ) {tBar η : ℝ}
    (htBar0 : 0 < tBar) (htBarε : tBar < ε) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    IsFesSequence g x ξStar ε β tBar η (fesSteps g x ξStar ε β tBar η)
      (fesSubgrads g x ξStar ε β tBar η) :=
  isFesSequence_fesSteps_of_mem_Icc hg x ξStar β htBar0 htBarε hη ⟨le_rfl, by linarith [hη.2]⟩
/-- Midpoint `FES` step-size sequence $t_{s+1} = (t_{s+1}^l + t_{s+1}^u) / 2$. -/
noncomputable def fesMidpointSteps (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x ξStar : EuclideanSpace ℝ (Fin n)) (ε β tBar : ℝ) : ℕ → ℝ :=
  fesSteps g x ξStar ε β tBar (1 / 2)
/-- Initial value of `fesMidpointSteps`. -/
@[simp] theorem fesMidpointSteps_zero (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x ξStar : EuclideanSpace ℝ (Fin n)) (ε β tBar : ℝ) :
    fesMidpointSteps g x ξStar ε β tBar 0 = tBar := by rfl
/-- Midpoint recurrence of `fesMidpointSteps`. -/
theorem fesMidpointSteps_succ (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x ξStar : EuclideanSpace ℝ (Fin n)) (ε β tBar : ℝ) (s : ℕ) :
    fesMidpointSteps g x ξStar ε β tBar (s + 1) =
      (fesLower g x ξStar β ε (fesMidpointSteps g x ξStar ε β tBar) (s + 1) +
        fesUpper g x ξStar β ε (fesMidpointSteps g x ξStar ε β tBar) (s + 1)) / 2 := by
  have heq : fesMidpointSteps g x ξStar ε β tBar = fesSteps g x ξStar ε β tBar (1 / 2) := rfl
  rw [heq, fesSteps_succ]; ring
/-- Canonical subgradient sequence along `fesMidpointSteps`. -/
noncomputable def fesCanonicalSubgrads (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x ξStar : EuclideanSpace ℝ (Fin n)) (ε β tBar : ℝ) : ℕ → EuclideanSpace ℝ (Fin n) :=
  fesSubgrads g x ξStar ε β tBar (1 / 2)
/-- For locally Lipschitz $g$, $0 < \bar t < \varepsilon$, and $\eta \in (0, 1/2)$, the midpoint
pair `(fesMidpointSteps ..., fesCanonicalSubgrads ...)` satisfies `IsFesSequence`. -/
theorem isFesSequence_fesMidpointSteps {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : LocallyLipschitz g) (x ξStar : EuclideanSpace ℝ (Fin n)) {ε : ℝ} (β : ℝ) {tBar η : ℝ}
    (htBar0 : 0 < tBar) (htBarε : tBar < ε) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    IsFesSequence g x ξStar ε β tBar η (fesMidpointSteps g x ξStar ε β tBar)
      (fesCanonicalSubgrads g x ξStar ε β tBar) :=
  isFesSequence_fesSteps_of_mem_Icc hg x ξStar β htBar0 htBarε hη ⟨hη.2.le, by linarith [hη.2]⟩
/-- Existence of a valid `FES` execution sequence for any locally Lipschitz objective. -/
theorem exists_isFesSequence {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : LocallyLipschitz g) (x ξStar : EuclideanSpace ℝ (Fin n)) {ε : ℝ} (β : ℝ) {tBar η : ℝ}
    (htBar0 : 0 < tBar) (htBarε : tBar < ε) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ (t : ℕ → ℝ) (ξ : ℕ → EuclideanSpace ℝ (Fin n)), IsFesSequence g x ξStar ε β tBar η t ξ :=
  ⟨_, _, isFesSequence_fesMidpointSteps hg x ξStar β htBar0 htBarε hη⟩

/-! ### Interval-Contraction Invariants, Limit Point, and Infinite Upper Updates -/

/-- Step-size set $T = \{\tau \in \mathbb{R} : g(x + \tau d) - g(x) \le -\beta \tau \|\xi^*\|\}$. -/
def fesDecreaseSet (g : EuclideanSpace ℝ (Fin n) → ℝ) (x ξStar : EuclideanSpace ℝ (Fin n))
    (β : ℝ) : Set ℝ := {τ | g (x + τ • normalizedSearchDir ξStar) - g x ≤ -β * τ * ‖ξStar‖}
/-- Definitional unfolding of `fesDecreaseSet`. -/
theorem fesDecreaseSet_def (g : EuclideanSpace ℝ (Fin n) → ℝ) (x ξStar : EuclideanSpace ℝ (Fin n))
    (β : ℝ) : fesDecreaseSet g x ξStar β =
      {τ | g (x + τ • normalizedSearchDir ξStar) - g x ≤ -β * τ * ‖ξStar‖} := by rfl
/-- Membership characterization for `fesDecreaseSet`. -/
@[simp, grind =] theorem mem_fesDecreaseSet_iff {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x ξStar : EuclideanSpace ℝ (Fin n)} {β τ : ℝ} : τ ∈ fesDecreaseSet g x ξStar β ↔
      g (x + τ • normalizedSearchDir ξStar) - g x ≤ -β * τ * ‖ξStar‖ := Iff.rfl
/-- Iteration-index set $S = \{s \in \mathbb{N} : t_{s+1}^u = t_s\}$ of upper-endpoint updates. -/
def fesUpperUpdateSet (g : EuclideanSpace ℝ (Fin n) → ℝ) (x ξStar : EuclideanSpace ℝ (Fin n))
    (β ε : ℝ) (t : ℕ → ℝ) : Set ℕ := {s | fesUpper g x ξStar β ε t (s + 1) = t s}
/-- Definitional unfolding of `fesUpperUpdateSet`. -/
theorem fesUpperUpdateSet_def (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x ξStar : EuclideanSpace ℝ (Fin n)) (β ε : ℝ) (t : ℕ → ℝ) :
    fesUpperUpdateSet g x ξStar β ε t = {s | fesUpper g x ξStar β ε t (s + 1) = t s} := by rfl
/-- Membership characterization for `fesUpperUpdateSet`. -/
@[simp, grind =] theorem mem_fesUpperUpdateSet_iff {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x ξStar : EuclideanSpace ℝ (Fin n)} {β ε : ℝ} {t : ℕ → ℝ} {s : ℕ} :
    s ∈ fesUpperUpdateSet g x ξStar β ε t ↔ fesUpper g x ξStar β ε t (s + 1) = t s := Iff.rfl
/-- At every iteration $s$, the trial step $t_s$ becomes either $t_{s+1}^l$ or $t_{s+1}^u$. -/
theorem fes_mem_endpoints (g : EuclideanSpace ℝ (Fin n) → ℝ) (x ξStar : EuclideanSpace ℝ (Fin n))
    (β ε : ℝ) (t : ℕ → ℝ) (s : ℕ) :
    t s = fesLower g x ξStar β ε t (s + 1) ∨ t s = fesUpper g x ξStar β ε t (s + 1) := by
  rcases le_or_gt (g (x + t s • normalizedSearchDir ξStar) - g x) (-β * t s * ‖ξStar‖) with
    hle | hgt
  · exact Or.inl (fesLower_succ_of_le hle).symm
  · exact Or.inr (fesUpper_succ_of_gt hgt).symm

private lemma fesLower_mem_fesDecreaseSet (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x ξStar : EuclideanSpace ℝ (Fin n)) (β ε : ℝ) (t : ℕ → ℝ) (s : ℕ) :
    fesLower g x ξStar β ε t s ∈ fesDecreaseSet g x ξStar β := by
  induction s with
  | zero => simp
  | succ s ih =>
    rcases le_or_gt (g (x + t s • normalizedSearchDir ξStar) - g x) (-β * t s * ‖ξStar‖) with
      hle | hgt
    · rw [fesLower_succ_of_le hle]; exact hle
    · rwa [fesLower_succ_of_gt hgt]

private lemma fes_strict_bracket {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x ξStar : EuclideanSpace ℝ (Fin n)} {ε β tBar η : ℝ} {t : ℕ → ℝ}
    {ξ : ℕ → EuclideanSpace ℝ (Fin n)} (htBar0 : 0 < tBar) (htBarε : tBar < ε)
    (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hseq : IsFesSequence g x ξStar ε β tBar η t ξ) (s : ℕ) :
    0 ≤ fesLower g x ξStar β ε t s ∧ fesLower g x ξStar β ε t s < t s ∧
      t s < fesUpper g x ξStar β ε t s ∧ fesUpper g x ξStar β ε t s ≤ ε := by
  induction s with
  | zero => simp [hseq.1, htBar0, htBarε]
  | succ s ih =>
    have hstep : 0 ≤ fesLower g x ξStar β ε t (s + 1) ∧
        fesLower g x ξStar β ε t (s + 1) < fesUpper g x ξStar β ε t (s + 1) ∧
        fesUpper g x ξStar β ε t (s + 1) ≤ ε := by
      rcases le_or_gt (g (x + t s • normalizedSearchDir ξStar) - g x) (-β * t s * ‖ξStar‖) with
        hle | hgt
      · rw [fesLower_succ_of_le hle, fesUpper_succ_of_le hle]
        exact ⟨ih.1.trans ih.2.1.le, ih.2.2.1, ih.2.2.2⟩
      · rw [fesLower_succ_of_gt hgt, fesUpper_succ_of_gt hgt]
        exact ⟨ih.1, ih.2.1, ih.2.2.1.le.trans ih.2.2.2⟩
    have hpos := mul_pos hη.1 (sub_pos.2 hstep.2.1)
    exact ⟨hstep.1, by linarith [(hseq.2.1 s).1], by linarith [(hseq.2.1 s).2], hstep.2.2⟩

/-- Monotonicity and strict positivity $0 \le t_s^l \le t_{s+1}^l < t_{s+1}^u \le t_s^u \le
\varepsilon$. -/
theorem fes_bounds_invariants {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x ξStar : EuclideanSpace ℝ (Fin n)} {ε β tBar η : ℝ} {t : ℕ → ℝ}
    {ξ : ℕ → EuclideanSpace ℝ (Fin n)} (htBar0 : 0 < tBar) (htBarε : tBar < ε)
    (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hseq : IsFesSequence g x ξStar ε β tBar η t ξ) (s : ℕ) :
    0 ≤ fesLower g x ξStar β ε t s ∧ fesLower g x ξStar β ε t s ≤ fesLower g x ξStar β ε t (s + 1) ∧
      fesLower g x ξStar β ε t (s + 1) < fesUpper g x ξStar β ε t (s + 1) ∧
      fesUpper g x ξStar β ε t (s + 1) ≤ fesUpper g x ξStar β ε t s ∧
      fesUpper g x ξStar β ε t s ≤ ε := by
  have h0 := fes_strict_bracket htBar0 htBarε hη hseq s
  rcases le_or_gt (g (x + t s • normalizedSearchDir ξStar) - g x) (-β * t s * ‖ξStar‖) with
    hle | hgt
  · rw [fesLower_succ_of_le hle, fesUpper_succ_of_le hle]
    exact ⟨h0.1, h0.2.1.le, h0.2.2.1, le_rfl, h0.2.2.2⟩
  · rw [fesLower_succ_of_gt hgt, fesUpper_succ_of_gt hgt]
    exact ⟨h0.1, le_rfl, h0.2.1, h0.2.2.1.le, h0.2.2.2⟩
/-- Every trial step $t_s$ of an `IsFesSequence` lies strictly inside $(0, \varepsilon)$. -/
theorem fes_step_mem_Ioo {g : EuclideanSpace ℝ (Fin n) → ℝ} {x ξStar : EuclideanSpace ℝ (Fin n)}
    {ε β tBar η : ℝ} {t : ℕ → ℝ} {ξ : ℕ → EuclideanSpace ℝ (Fin n)} (htBar0 : 0 < tBar)
    (htBarε : tBar < ε) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hseq : IsFesSequence g x ξStar ε β tBar η t ξ) (s : ℕ) : t s ∈ Set.Ioo (0 : ℝ) ε := by
  have h := fes_strict_bracket htBar0 htBarε hη hseq s
  exact ⟨h.1.trans_lt h.2.1, h.2.2.1.trans_le h.2.2.2⟩
/-- When $\xi^* \neq 0$, every trial subgradient $\xi_s$ belongs to `goldsteinOpenSubdiff g ε x`. -/
theorem fes_subgrad_mem_goldsteinOpenSubdiff {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x ξStar : EuclideanSpace ℝ (Fin n)} {ε β tBar η : ℝ} {t : ℕ → ℝ}
    {ξ : ℕ → EuclideanSpace ℝ (Fin n)} (htBar0 : 0 < tBar) (htBarε : tBar < ε)
    (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hseq : IsFesSequence g x ξStar ε β tBar η t ξ)
    (hξStar : ξStar ≠ 0) (s : ℕ) : ξ s ∈ goldsteinOpenSubdiff g ε x := by
  have ht := fes_step_mem_Ioo htBar0 htBarε hη hseq s
  refine mem_goldsteinOpenSubdiff_of_mem_clarkeGradSubdiff ?_ (hseq.2.2 s)
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg ht.1.le, norm_normalizedSearchDir hξStar, mul_one]; exact ht.2
/-- Geometric contraction $0 < t_{s+1}^u - t_{s+1}^l \le (1 - \eta) (t_s^u - t_s^l)$ for $s \ge 1$.
-/
theorem fes_interval_contract {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x ξStar : EuclideanSpace ℝ (Fin n)} {ε β tBar η : ℝ} {t : ℕ → ℝ}
    {ξ : ℕ → EuclideanSpace ℝ (Fin n)} (htBar0 : 0 < tBar) (htBarε : tBar < ε)
    (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hseq : IsFesSequence g x ξStar ε β tBar η t ξ)
    {s : ℕ} (hs : 1 ≤ s) :
    0 < fesUpper g x ξStar β ε t (s + 1) - fesLower g x ξStar β ε t (s + 1) ∧
      fesUpper g x ξStar β ε t (s + 1) - fesLower g x ξStar β ε t (s + 1) ≤
        (1 - η) * (fesUpper g x ξStar β ε t s - fesLower g x ξStar β ε t s) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hs)
  refine ⟨sub_pos.2 (fes_bounds_invariants htBar0 htBarε hη hseq (k + 1)).2.2.1, ?_⟩
  rcases le_or_gt (g (x + t (k + 1) • normalizedSearchDir ξStar) - g x)
      (-β * t (k + 1) * ‖ξStar‖) with hle | hgt
  · rw [fesLower_succ_of_le hle, fesUpper_succ_of_le hle]; linarith [(hseq.2.1 k).1]
  · rw [fesLower_succ_of_gt hgt, fesUpper_succ_of_gt hgt]; linarith [(hseq.2.1 k).2]
/-- Along an `IsFesSequence`, $s \in \mathrm{fesUpperUpdateSet}$ iff Armijo decrease fails at $t_s$.
-/
theorem mem_fesUpperUpdateSet_iff_gt {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x ξStar : EuclideanSpace ℝ (Fin n)} {ε β tBar η : ℝ} {t : ℕ → ℝ}
    {ξ : ℕ → EuclideanSpace ℝ (Fin n)} (htBar0 : 0 < tBar) (htBarε : tBar < ε)
    (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hseq : IsFesSequence g x ξStar ε β tBar η t ξ) (s : ℕ) :
    s ∈ fesUpperUpdateSet g x ξStar β ε t ↔
      -(β * t s * ‖ξStar‖) < g (x + t s • normalizedSearchDir ξStar) - g x := by
  rw [mem_fesUpperUpdateSet_iff]
  have hlt := (fes_strict_bracket htBar0 htBarε hη hseq s).2.2.1
  rcases le_or_gt (g (x + t s • normalizedSearchDir ξStar) - g x) (-β * t s * ‖ξStar‖) with
    hle | hgt
  · rw [fesUpper_succ_of_le hle]; exact ⟨fun heq ↦ absurd heq hlt.ne', fun h ↦ by linarith⟩
  · rw [fesUpper_succ_of_gt hgt]; exact ⟨fun _ ↦ by linarith, fun _ ↦ rfl⟩

/-- Existence of a common limit $t^* \in [0, \varepsilon]$ with $t_s^u \downarrow t^*$,
$t_s^l \uparrow t^*$, $t_s \to t^*$, and $t^* \in \mathrm{fesDecreaseSet}$. -/
theorem exists_tendsto_fes_limit {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Continuous g)
    {x ξStar : EuclideanSpace ℝ (Fin n)} {ε β tBar η : ℝ} {t : ℕ → ℝ}
    {ξ : ℕ → EuclideanSpace ℝ (Fin n)} (htBar0 : 0 < tBar) (htBarε : tBar < ε)
    (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hseq : IsFesSequence g x ξStar ε β tBar η t ξ) :
    ∃ tStar ∈ Set.Icc (0 : ℝ) ε, Antitone (fesUpper g x ξStar β ε t) ∧
      Tendsto (fesUpper g x ξStar β ε t) atTop (𝓝 tStar) ∧ Monotone (fesLower g x ξStar β ε t) ∧
      Tendsto (fesLower g x ξStar β ε t) atTop (𝓝 tStar) ∧ Tendsto t atTop (𝓝 tStar) ∧
      tStar ∈ fesDecreaseSet g x ξStar β := by
  set tl := fesLower g x ξStar β ε t; set tu := fesUpper g x ξStar β ε t
  have hinv := fes_bounds_invariants htBar0 htBarε hη hseq
  have hbr := fes_strict_bracket htBar0 htBarε hη hseq
  have hmono : Monotone tl := monotone_nat_of_le_succ fun s ↦ (hinv s).2.1
  have hanti : Antitone tu := antitone_nat_of_succ_le fun s ↦ (hinv s).2.2.2.1
  let tStar : ℝ := ⨆ s, tl s
  have htl_tend : Tendsto tl atTop (𝓝 tStar) := tendsto_atTop_ciSup hmono
    ⟨ε, by rintro _ ⟨s, rfl⟩; exact ((hbr s).2.1.trans (hbr s).2.2.1).le.trans (hinv s).2.2.2.2⟩
  have hpow_le : ∀ k : ℕ, tu (k + 1) - tl (k + 1) ≤ (1 - η) ^ k * (tu 1 - tl 1) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      exact ((fes_interval_contract htBar0 htBarε hη hseq (Nat.succ_pos k)).2.trans
        (mul_le_mul_of_nonneg_left ih (by linarith [hη.2]))).trans_eq (by ring)
  have hdiff_zero : Tendsto (fun s ↦ tu s - tl s) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).1 <|
      squeeze_zero (fun k ↦ (sub_pos.2 (hinv k).2.2.1).le) hpow_le <| by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [hη.2])
          (by linarith [hη.1])).mul_const (tu 1 - tl 1)
  have htu_tend : Tendsto tu atTop (𝓝 tStar) := by
    simpa using (htl_tend.add hdiff_zero).congr fun s ↦ by ring
  have h1 : Tendsto (fun s ↦ g (x + tl s • normalizedSearchDir ξStar) - g x) atTop
      (𝓝 (g (x + tStar • normalizedSearchDir ξStar) - g x)) :=
    ((hg.tendsto _).comp (tendsto_const_nhds.add
      (htl_tend.smul_const (normalizedSearchDir ξStar)))).sub tendsto_const_nhds
  exact ⟨tStar, ⟨ge_of_tendsto' htl_tend fun s ↦ (hinv s).1,
      le_of_tendsto' htu_tend fun s ↦ (hinv s).2.2.2.2⟩, hanti, htu_tend, hmono, htl_tend,
    tendsto_of_tendsto_of_tendsto_of_le_of_le htl_tend htu_tend
      (fun s ↦ (hbr s).2.1.le) (fun s ↦ (hbr s).2.2.1.le),
    le_of_tendsto_of_tendsto h1 ((tendsto_const_nhds.mul htl_tend).mul tendsto_const_nhds)
      (Eventually.of_forall fun s ↦ fesLower_mem_fesDecreaseSet g x ξStar β ε t s)⟩

/-- If $g(x + \bar t d) - g(x) > -\beta \bar t \|\xi^*\|$, then `fesUpperUpdateSet` is infinite
along any `IsFesSequence`. -/
theorem infinite_fesUpperUpdateSet {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Continuous g)
    {x ξStar : EuclideanSpace ℝ (Fin n)} {ε β tBar η : ℝ} {t : ℕ → ℝ}
    {ξ : ℕ → EuclideanSpace ℝ (Fin n)} (htBar0 : 0 < tBar) (htBarε : tBar < ε)
    (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hseq : IsFesSequence g x ξStar ε β tBar η t ξ)
    (hviol : -(β * tBar * ‖ξStar‖) < g (x + tBar • normalizedSearchDir ξStar) - g x) :
    (fesUpperUpdateSet g x ξStar β ε t).Infinite := by
  set S := fesUpperUpdateSet g x ξStar β ε t
  have h0S : 0 ∈ S := (mem_fesUpperUpdateSet_iff_gt htBar0 htBarε hη hseq 0).2 (hseq.1 ▸ hviol)
  by_contra hnot
  have hfin : S.Finite := Set.not_infinite.1 hnot
  let m : ℕ := hfin.toFinset.max' ⟨0, hfin.mem_toFinset.2 h0S⟩
  have hmS : m ∈ S := hfin.mem_toFinset.1 (Finset.max'_mem hfin.toFinset _)
  have hconst : ∀ j : ℕ, fesUpper g x ξStar β ε t (m + 1 + j) =
      fesUpper g x ξStar β ε t (m + 1) := fun j ↦ by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hk_not : m + 1 + j ∉ S := fun hkS ↦
        Nat.not_lt_of_ge (Finset.le_max' hfin.toFinset _ (hfin.mem_toFinset.2 hkS)) (by omega)
      have hle : g (x + t (m + 1 + j) • normalizedSearchDir ξStar) - g x ≤
          -β * t (m + 1 + j) * ‖ξStar‖ := by
        linarith [mt (mem_fesUpperUpdateSet_iff_gt htBar0 htBarε hη hseq (m + 1 + j)).2 hk_not]
      rw [show m + 1 + (j + 1) = (m + 1 + j) + 1 by omega, fesUpper_succ_of_le hle, ih]
  obtain ⟨tStar, _, _, htu_tend, _, _, _, htStar_dec⟩ :=
    exists_tendsto_fes_limit hg htBar0 htBarε hη hseq
  have hsub : Tendsto (fun j ↦ fesUpper g x ξStar β ε t (m + 1 + j)) atTop (𝓝 tStar) := by
    simpa [Nat.add_comm] using (tendsto_add_atTop_iff_nat (m + 1)).2 htu_tend
  have htStar_eq : tStar = t m :=
    (tendsto_nhds_unique hsub (tendsto_const_nhds.congr fun j ↦ (hconst j).symm)).trans
      (mem_fesUpperUpdateSet_iff.1 hmS)
  have hm_gt := (mem_fesUpperUpdateSet_iff_gt htBar0 htBarε hη hseq m).1 hmS
  have hdec := mem_fesDecreaseSet_iff.1 htStar_dec; rw [htStar_eq] at hdec; linarith

/-- Infinitude of `fesUpperUpdateSet` when objective index $i$ belongs to `(lbls ...).2`. -/
theorem infinite_fesUpperUpdateSet_of_mem_lbls {p : ℕ} {f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {i : Fin p} (hf : Continuous (f i)) {x ξStar : EuclideanSpace ℝ (Fin n)} {ε β tBar r t0 η : ℝ}
    {τ : ℕ} {t : ℕ → ℝ} {ξ : ℕ → EuclideanSpace ℝ (Fin n)} (htBar0 : 0 < tBar) (htBarε : tBar < ε)
    (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hseq : IsFesSequence (f i) x ξStar ε β tBar η t ξ)
    (hi : i ∈ (lbls f x ξStar β tBar r t0 τ).2) :
    (fesUpperUpdateSet (f i) x ξStar β ε t).Infinite :=
  infinite_fesUpperUpdateSet hf htBar0 htBarε hη hseq (lt_of_mem_lbls_snd hi)

/-! ### Finite Termination Under Weak Upper Semismoothness and the `fes` Operator -/

/-- Finite termination of `FES`: for weakly upper semismooth $g$, $\xi^* \neq 0$,
$0 < \bar t < \varepsilon$, $\beta < c$, $\eta \in (0, 1/2)$, and strict Armijo failure at
$\bar t$, every `IsFesSequence` reaches $s$ with $\xi_s \in \partial_\varepsilon g(x)$ and
$\langle \xi_s, d \rangle \ge -c \|\xi^*\|$. -/
theorem fes_terminates {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : IsWeaklyUpperSemismooth g)
    {x ξStar : EuclideanSpace ℝ (Fin n)} {ε β tBar c η : ℝ} {t : ℕ → ℝ}
    {ξ : ℕ → EuclideanSpace ℝ (Fin n)} (hξStar : ξStar ≠ 0) (htBar0 : 0 < tBar) (htBarε : tBar < ε)
    (hβc : β < c) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hseq : IsFesSequence g x ξStar ε β tBar η t ξ)
    (hviol : -(β * tBar * ‖ξStar‖) < g (x + tBar • normalizedSearchDir ξStar) - g x) :
    ∃ s : ℕ, ξ s ∈ goldsteinOpenSubdiff g ε x ∧
      -c * ‖ξStar‖ ≤ ⟪ξ s, normalizedSearchDir ξStar⟫_ℝ := by
  by_contra hno
  have hlt_all : ∀ s, ⟪ξ s, normalizedSearchDir ξStar⟫_ℝ < -c * ‖ξStar‖ := fun s ↦
    lt_of_not_ge fun hge ↦ hno ⟨s, fes_subgrad_mem_goldsteinOpenSubdiff htBar0 htBarε hη
      hseq hξStar s, hge⟩
  set d := normalizedSearchDir ξStar
  obtain ⟨tStar, _, hanti, htu_tend, _, _, ht_tend, htStar_dec⟩ :=
    exists_tendsto_fes_limit hg.continuous htBar0 htBarε hη hseq
  have hdec : g (x + tStar • d) - g x ≤ -β * tStar * ‖ξStar‖ := mem_fesDecreaseSet_iff.1 htStar_dec
  have hS_inf := infinite_fesUpperUpdateSet hg.continuous htBar0 htBarε hη hseq hviol
  choose nxt hnxt_mem hnxt_gt using fun k : ℕ ↦ hS_inf.exists_gt k
  let φ : ℕ → ℕ := fun k ↦ Nat.rec 0 (fun _ acc ↦ nxt acc) k
  have hφ_mem : ∀ k, φ k ∈ fesUpperUpdateSet g x ξStar β ε t := fun k ↦ by
    induction k <;> [exact (mem_fesUpperUpdateSet_iff_gt htBar0 htBarε hη hseq 0).2
      (hseq.1 ▸ hviol); exact hnxt_mem _]
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ hnxt_gt (φ k)
  let z : EuclideanSpace ℝ (Fin n) := x + tStar • d; let h : ℕ → ℝ := fun k ↦ t (φ k) - tStar
  have hh_pos : ∀ k, 0 < h k := fun k ↦ by
    have hk_gt : -(β * t (φ k) * ‖ξStar‖) < g (x + t (φ k) • d) - g x :=
      (mem_fesUpperUpdateSet_iff_gt htBar0 htBarε hη hseq (φ k)).1 (hφ_mem k)
    have htu_ge : tStar ≤ t (φ k) := (mem_fesUpperUpdateSet_iff.1 (hφ_mem k)) ▸
      le_of_tendsto htu_tend (eventually_atTop.2 ⟨φ k + 1, fun m hm ↦ hanti hm⟩)
    exact sub_pos.2 (lt_of_le_of_ne htu_ge fun hEq ↦ by rw [← hEq] at hk_gt; linarith)
  have hh_zero : Tendsto h atTop (𝓝 0) := by
    simpa [h] using (ht_tend.comp hφ_strict.tendsto_atTop).sub_const tStar
  have hpt_eq : ∀ k, z + h k • d = x + t (φ k) • d := fun k ↦ by simp only [z, h, sub_smul]; abel
  have hξ_sub : ∀ k, ξ (φ k) ∈ clarkeGradSubdiff g (z + h k • d) := fun k ↦ by
    rw [hpt_eq k]; exact hseq.2.2 (φ k)
  have hsemi := hg.liminf_div_le_limsup_inner z d (fun k ↦ ξ (φ k)) h hh_pos hh_zero hξ_sub
  have hlow : -β * ‖ξStar‖ ≤ Filter.liminf (fun i ↦ (g (z + h i • d) - g z) / h i) atTop :=
    Filter.le_liminf_of_le (isBoundedUnder_diffQuotient_of_locallyLipschitz
      hg.locallyLipschitz z d hh_pos hh_zero).2.2.2 (Eventually.of_forall fun k ↦ by
      have hk_gt : -(β * t (φ k) * ‖ξStar‖) < g (x + t (φ k) • d) - g x :=
        (mem_fesUpperUpdateSet_iff_gt htBar0 htBarε hη hseq (φ k)).1 (hφ_mem k)
      refine (le_div_iff₀ (hh_pos k)).2 ?_
      calc (-β * ‖ξStar‖) * h k = -(β * t (φ k) * ‖ξStar‖) - (-β * tStar * ‖ξStar‖) := by
            dsimp only [h]; ring
        _ ≤ (g (x + t (φ k) • d) - g x) - (g (x + tStar • d) - g x) := by linarith
        _ = g (z + h k • d) - g z := by rw [hpt_eq k]; dsimp only [z]; ring)
  have hhigh : Filter.limsup (fun i ↦ ⟪ξ (φ i), d⟫_ℝ) atTop ≤ -c * ‖ξStar‖ :=
    Filter.limsup_le_of_le (isBoundedUnder_inner_clarkeGradSubdiff_of_locallyLipschitz
      hg.locallyLipschitz z d hh_pos hh_zero hξ_sub).2.2.1
      (Eventually.of_forall fun k ↦ (hlt_all (φ k)).le)
  nlinarith [norm_pos_iff.2 hξStar, hlow.trans (hsemi.trans hhigh)]

/-- Finite termination of `FES` for any objective $f_i$ with $i \in (\mathrm{lbls}\ldots).2$. -/
theorem fes_terminates_of_mem_lbls {p : ℕ} {f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin p}
    (hf : IsWeaklyUpperSemismooth (f i)) {x ξStar : EuclideanSpace ℝ (Fin n)}
    {ε β tBar r t0 c η : ℝ} {τ : ℕ} {t : ℕ → ℝ} {ξ : ℕ → EuclideanSpace ℝ (Fin n)}
    (hξStar : ξStar ≠ 0) (htBar0 : 0 < tBar) (htBarε : tBar < ε) (hβc : β < c)
    (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hseq : IsFesSequence (f i) x ξStar ε β tBar η t ξ)
    (hi : i ∈ (lbls f x ξStar β tBar r t0 τ).2) :
    ∃ s : ℕ, ξ s ∈ goldsteinOpenSubdiff (f i) ε x ∧
      -c * ‖ξStar‖ ≤ ⟪ξ s, normalizedSearchDir ξStar⟫_ℝ :=
  fes_terminates hf hξStar htBar0 htBarε hβc hη hseq (lt_of_mem_lbls_snd hi)

/-- Concrete `FES` subgradient operator returning the first iterate along `fesSteps` and
`fesSubgrads` that satisfies $\langle \xi_s, d \rangle \ge -c \|\xi^*\|$. -/
noncomputable def fes (g : EuclideanSpace ℝ (Fin n) → ℝ) (x ξStar : EuclideanSpace ℝ (Fin n))
    (ε β tBar c η : ℝ) : EuclideanSpace ℝ (Fin n) :=
  @dite _ (∃ s : ℕ, -c * ‖ξStar‖ ≤
      ⟪fesSubgrads g x ξStar ε β tBar η s, normalizedSearchDir ξStar⟫_ℝ)
    (Classical.propDecidable _)
    (fun h ↦ fesSubgrads g x ξStar ε β tBar η (@Nat.find _ (fun _ ↦ Classical.propDecidable _) h))
    (fun _ ↦ fesSubgrads g x ξStar ε β tBar η 0)
/-- Definitional unfolding of `fes`. -/
theorem fes_def (g : EuclideanSpace ℝ (Fin n) → ℝ) (x ξStar : EuclideanSpace ℝ (Fin n))
    (ε β tBar c η : ℝ) : fes g x ξStar ε β tBar c η =
      @dite _ (∃ s : ℕ, -c * ‖ξStar‖ ≤
          ⟪fesSubgrads g x ξStar ε β tBar η s, normalizedSearchDir ξStar⟫_ℝ)
        (Classical.propDecidable _)
        (fun h ↦ fesSubgrads g x ξStar ε β tBar η
          (@Nat.find _ (fun _ ↦ Classical.propDecidable _) h))
        (fun _ ↦ fesSubgrads g x ξStar ε β tBar η 0) := by rfl
/-- Specification of `fes`: returns $\xi \in \partial_\varepsilon g(x)$ satisfying
$\langle \xi, d \rangle \ge -c \|\xi^*\|$. -/
theorem fes_spec {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : IsWeaklyUpperSemismooth g)
    {x ξStar : EuclideanSpace ℝ (Fin n)} {ε β tBar c η : ℝ} (hξStar : ξStar ≠ 0)
    (htBar0 : 0 < tBar) (htBarε : tBar < ε) (hβc : β < c) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hviol : -(β * tBar * ‖ξStar‖) < g (x + tBar • normalizedSearchDir ξStar) - g x) :
    fes g x ξStar ε β tBar c η ∈ goldsteinOpenSubdiff g ε x ∧
      -c * ‖ξStar‖ ≤ ⟪fes g x ξStar ε β tBar c η, normalizedSearchDir ξStar⟫_ℝ := by
  have hseq := isFesSequence_fesSteps hg.locallyLipschitz x ξStar β htBar0 htBarε hη
  obtain ⟨s₀, _, hs₀⟩ := fes_terminates hg hξStar htBar0 htBarε hβc hη hseq hviol
  rw [fes_def]; split_ifs with hex
  · exact ⟨fes_subgrad_mem_goldsteinOpenSubdiff htBar0 htBarε hη hseq hξStar _,
      @Nat.find_spec _ (fun _ ↦ Classical.propDecidable _) hex⟩
  · exact (hex ⟨s₀, hs₀⟩).elim
/-- Specification of `fes` on any objective $f_i$ belonging to `(lbls f x ξStar β tBar r t0 τ).2`.
-/
theorem fes_spec_of_mem_lbls {p : ℕ} {f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin p}
    (hf : IsWeaklyUpperSemismooth (f i)) {x ξStar : EuclideanSpace ℝ (Fin n)}
    {ε β tBar r t0 c η : ℝ} {τ : ℕ} (hξStar : ξStar ≠ 0) (htBar0 : 0 < tBar)
    (htBarε : tBar < ε) (hβc : β < c) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hi : i ∈ (lbls f x ξStar β tBar r t0 τ).2) :
    fes (f i) x ξStar ε β tBar c η ∈ goldsteinOpenSubdiff (f i) ε x ∧
      -c * ‖ξStar‖ ≤ ⟪fes (f i) x ξStar ε β tBar c η, normalizedSearchDir ξStar⟫_ℝ :=
  fes_spec hf hξStar htBar0 htBarε hβc hη (lt_of_mem_lbls_snd hi)

end Papers.arxiv_2406_14905
