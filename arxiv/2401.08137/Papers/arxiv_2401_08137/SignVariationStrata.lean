module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengmeng Gao, Dun Zhou, "Dynamics of a
   class of time-period strongly 2-cooperative system: Integer-valued Lyapunov function and
   embedding property of limit sets", arXiv:2401.08137, https://arxiv.org/abs/2401.08137, DOI:
   https://doi.org/10.1016/j.jde.2025.01.004. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08137.SingleZeroPerturbation

/-!
# Sign-Variation Level Strata, Boundary Strata, and Active Zero Sets

This module develops the level-set stratification of $\mathbb{R}^n \setminus \{0\}$ from Section 3
of Gao–Zhou (`main.tex` L478–616):

1. **Level strata $m_h, M_h, N_h, \widetilde{N}_h, \theta_h$**:
   `minStratum`, `maxStratum`, `boundaryStratum`, `maxBoundaryStratum`, `upperOpenSet`
   ($\theta_h$), `lowerOpenSet` ($\theta^M_h$), openness of $\theta_h$ (`isOpen_upperOpenSet`,
   Lemma `\ref{theta openset}`), characterization of interiors, and local boundary coincidence
   `frontier_minStratum_locally_subset_boundaryStratum` (Lemma `\ref{locally coincide}`).
2. **Zero-count stratification $N_{h,q}, M_{h,q}$ and active zero sets $I_x, I_x^M$**:
   `zeroCount`, upper semicontinuity `zeroCount_le_of_mem_ball`, `zeroCountStratum`,
   `zeroCountMaxStratum`, the source's verbatim printed `printedStratum`, `activeZeroSet` ($I_x$),
   `activeZeroSetMax` ($I_x^M$), and nonemptiness on $N_h$ and $\widetilde{N}_h$.
3. **Nontriviality witnesses**:
   explicit `Fin 3` witnesses inside and outside `boundaryStratum 1`.

## Main declarations

- `Papers.«arxiv-2401.08137».minStratum`, `Papers.«arxiv-2401.08137».maxStratum`,
  `Papers.«arxiv-2401.08137».boundaryStratum`, `Papers.«arxiv-2401.08137».maxBoundaryStratum`,
  `Papers.«arxiv-2401.08137».upperOpenSet`, `Papers.«arxiv-2401.08137».lowerOpenSet`.
- `Papers.«arxiv-2401.08137».isOpen_upperOpenSet`,
  `Papers.«arxiv-2401.08137».frontier_minStratum_locally_subset_boundaryStratum`,
  `Papers.«arxiv-2401.08137».mem_boundaryStratum_iff_exists_zero`.
- `Papers.«arxiv-2401.08137».zeroCount`, `Papers.«arxiv-2401.08137».zeroCountStratum`,
  `Papers.«arxiv-2401.08137».zeroCountMaxStratum`, `Papers.«arxiv-2401.08137».printedStratum`,
  `Papers.«arxiv-2401.08137».activeZeroSet`, `Papers.«arxiv-2401.08137».activeZeroSetMax`,
  `Papers.«arxiv-2401.08137».activeZeroSet_nonempty_of_mem_boundaryStratum`,
  `Papers.«arxiv-2401.08137».activeZeroSet_inter_nonempty_on_zeroCountStratum`.

## Source correspondence

Corresponds to `main.tex` (Section 3, L478–616):
- `\label{theta openset}` (L478–496): `minStratum`, `boundaryStratum`, `upperOpenSet`,
  `isOpen_upperOpenSet`, `mem_boundaryStratum_iff_exists_zero`.
- `\label{locally coincide}` (L521–544): `frontier_minStratum_locally_subset_boundaryStratum`.
- `N_{h,q}`, `I_x`, `\label{lem Ix cap Ix not nothing}` (L549–616): `zeroCountStratum`,
  `printedStratum`, `activeZeroSet`, `activeZeroSet_nonempty_of_mem_boundaryStratum`,
  `activeZeroSet_inter_nonempty_on_zeroCountStratum`.

## Formalization notes

- `\label{lem Ix cap Ix not nothing}` (`main.tex` L549–616) and `N_{h,q}` definition: at $q = 0$,
  $N_{h,0} = \mathrm{Int}\, m_h$ (`zeroCountStratum h 0 = printedStratum h 0`) has
  $I_x = \emptyset$; at $q = 1$, arbitrarily close points in `printedStratum 1 1` ($n = 6, h = 1$)
  can have disjoint active zero sets (see `Counterexamples.lean` and `README.md`). On
  `zeroCountStratum h q` with $1 \le q$, `activeZeroSet_inter_nonempty_on_zeroCountStratum` proves
  local equality and nonempty intersection of active zero sets.
-/

public section

namespace Papers.arxiv_2401_08137

open Filter Function Set Topology

section LevelStrata

variable {n : ℕ} [NeZero n]

/-- Lower sign-variation stratum
$m_h = \{x \in \mathbb{R}^n \setminus \{0\} \mid \sigma_m(x) = h\}$. -/
noncomputable def minStratum (h : ℕ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | x ≠ 0 ∧ sigmaMin x = h}

theorem minStratum_def (h : ℕ) :
    minStratum (n := n) h = {x : Fin n → ℝ | x ≠ 0 ∧ sigmaMin x = h} := (rfl)

@[simp, grind =]
theorem mem_minStratum_iff {h : ℕ} {x : Fin n → ℝ} :
    x ∈ minStratum h ↔ x ≠ 0 ∧ sigmaMin x = h := Iff.rfl

/-- Upper sign-variation stratum
$M_h = \{x \in \mathbb{R}^n \setminus \{0\} \mid \sigma_M(x) = h\}$. -/
noncomputable def maxStratum (h : ℕ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | x ≠ 0 ∧ sigmaMax x = h}

theorem maxStratum_def (h : ℕ) :
    maxStratum (n := n) h = {x : Fin n → ℝ | x ≠ 0 ∧ sigmaMax x = h} := (rfl)

@[simp, grind =]
theorem mem_maxStratum_iff {h : ℕ} {x : Fin n → ℝ} :
    x ∈ maxStratum h ↔ x ≠ 0 ∧ sigmaMax x = h := Iff.rfl

/-- Boundary stratum $N_h = \partial m_h \cap m_h$. -/
noncomputable def boundaryStratum (h : ℕ) : Set (Fin n → ℝ) :=
  frontier (minStratum h) ∩ minStratum h

theorem boundaryStratum_def (h : ℕ) :
    boundaryStratum (n := n) h = frontier (minStratum h) ∩ minStratum h := (rfl)

@[simp, grind =]
theorem mem_boundaryStratum_iff {h : ℕ} {x : Fin n → ℝ} :
    x ∈ boundaryStratum h ↔ x ∈ frontier (minStratum h) ∧ x ∈ minStratum h := Iff.rfl

/-- Upper boundary stratum $\widetilde{N}_h = \partial M_h \cap M_h$. -/
noncomputable def maxBoundaryStratum (h : ℕ) : Set (Fin n → ℝ) :=
  frontier (maxStratum h) ∩ maxStratum h

theorem maxBoundaryStratum_def (h : ℕ) :
    maxBoundaryStratum (n := n) h = frontier (maxStratum h) ∩ maxStratum h := (rfl)

@[simp, grind =]
theorem mem_maxBoundaryStratum_iff {h : ℕ} {x : Fin n → ℝ} :
    x ∈ maxBoundaryStratum h ↔ x ∈ frontier (maxStratum h) ∧ x ∈ maxStratum h := Iff.rfl

/-- Upper open set $\theta_h = \{x \in \mathbb{R}^n \mid \sigma_m(x) > h\}$ (`main.tex` L479). -/
noncomputable def upperOpenSet (h : ℕ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | h < sigmaMin x}

theorem upperOpenSet_def (h : ℕ) :
    upperOpenSet (n := n) h = {x : Fin n → ℝ | h < sigmaMin x} := (rfl)

@[simp, grind =]
theorem mem_upperOpenSet_iff {h : ℕ} {x : Fin n → ℝ} :
    x ∈ upperOpenSet h ↔ h < sigmaMin x := Iff.rfl

/-- Lower open set $\theta^M_h = \{x \in \mathbb{R}^n \mid \sigma_M(x) < h\}$ (time-reversal dual
of $\theta_h$). -/
noncomputable def lowerOpenSet (h : ℕ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | sigmaMax x < h}

theorem lowerOpenSet_def (h : ℕ) :
    lowerOpenSet (n := n) h = {x : Fin n → ℝ | sigmaMax x < h} := (rfl)

@[simp, grind =]
theorem mem_lowerOpenSet_iff {h : ℕ} {x : Fin n → ℝ} :
    x ∈ lowerOpenSet h ↔ sigmaMax x < h := Iff.rfl

/-- **Lemma `\ref{theta openset}`**: $\theta_h = \{x \mid \sigma_m(x) > h\}$ is open in
$\mathbb{R}^n$ for every `h`. -/
theorem isOpen_upperOpenSet (h : ℕ) : IsOpen (upperOpenSet (n := n) h) := by
  rw [Metric.isOpen_iff]; intro x hx
  obtain ⟨r₀, hr₀, hball⟩ := sigmaMin_le_sigmaMin_of_mem_ball x
  exact ⟨r₀, hr₀, fun y hy ↦ lt_of_lt_of_le (mem_upperOpenSet_iff.mp hx) (hball y hy).1⟩

/-- Dual openness of $\{x \mid \sigma_M(x) < h\}$ in $\mathbb{R}^n$. -/
theorem isOpen_lowerOpenSet (h : ℕ) : IsOpen (lowerOpenSet (n := n) h) := by
  rw [Metric.isOpen_iff]; intro x hx
  obtain ⟨r₀, hr₀, hball⟩ := sigmaMin_le_sigmaMin_of_mem_ball x
  exact ⟨r₀, hr₀, fun y hy ↦ lt_of_le_of_lt (hball y hy).2 (mem_lowerOpenSet_iff.mp hx)⟩

/-- For `x ∈ minStratum h`, `x ∈ interior (minStratum h)` iff `x ∈ lambdaSet`. -/
theorem mem_interior_minStratum_iff {h : ℕ} {x : Fin n → ℝ} (hx : x ∈ minStratum h) :
    x ∈ interior (minStratum h) ↔ x ∈ lambdaSet := by
  constructor
  · intro hx_int
    obtain ⟨U, hU_sub, hU_open, hxU⟩ := mem_interior.mp hx_int
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open x hxU
    have heq : sigmaMin x = sigmaMax x := by
      refine le_antisymm (sigmaMin_le_sigmaMax x) ?_
      obtain ⟨r₀, hr₀, _, hatt⟩ := exists_ball_sigmaMin_sigmaMax x
      obtain ⟨y, hy_mem, hy_max⟩ := (hatt (min r r₀) (lt_min hr hr₀)).2
      have hy_min : y ∈ minStratum h :=
        hU_sub (hball (Metric.ball_subset_ball (min_le_left _ _) hy_mem.1))
      rw [← hy_max, ← sigmaMin_eq_sigma_of_mem_lambdaSet hy_mem.2,
        (mem_minStratum_iff.mp hy_min).2, (mem_minStratum_iff.mp hx).2]
    exact (mem_lambdaSet_iff_sigmaMin_eq_sigmaMax (mem_minStratum_iff.mp hx).1).mpr heq
  · intro hx_lam
    obtain ⟨U, hU_open, hxU, hU_sub, hU_const⟩ := locally_constant_sigma_on_lambdaSet hx_lam
    refine mem_interior.mpr ⟨U, fun y hy ↦ mem_minStratum_iff.mpr
      ⟨ne_zero_of_mem_lambdaSet (hU_sub hy), ?_⟩, hU_open, hxU⟩
    rw [sigmaMin_eq_sigma_of_mem_lambdaSet (hU_sub hy), hU_const y hy,
      ← sigmaMin_eq_sigma_of_mem_lambdaSet hx_lam, (mem_minStratum_iff.mp hx).2]

/-- Dual characterization of `interior (maxStratum h)`. -/
theorem mem_interior_maxStratum_iff {h : ℕ} {x : Fin n → ℝ} (hx : x ∈ maxStratum h) :
    x ∈ interior (maxStratum h) ↔ x ∈ lambdaSet := by
  constructor
  · intro hx_int
    obtain ⟨U, hU_sub, hU_open, hxU⟩ := mem_interior.mp hx_int
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open x hxU
    have heq : sigmaMin x = sigmaMax x := by
      refine le_antisymm (sigmaMin_le_sigmaMax x) ?_
      obtain ⟨r₀, hr₀, _, hatt⟩ := exists_ball_sigmaMin_sigmaMax x
      obtain ⟨y, hy_mem, hy_min⟩ := (hatt (min r r₀) (lt_min hr hr₀)).1
      have hy_max : y ∈ maxStratum h :=
        hU_sub (hball (Metric.ball_subset_ball (min_le_left _ _) hy_mem.1))
      rw [← hy_min, ← sigmaMax_eq_sigma_of_mem_lambdaSet hy_mem.2,
        (mem_maxStratum_iff.mp hy_max).2, (mem_maxStratum_iff.mp hx).2]
    exact (mem_lambdaSet_iff_sigmaMin_eq_sigmaMax (mem_maxStratum_iff.mp hx).1).mpr heq
  · intro hx_lam
    obtain ⟨U, hU_open, hxU, hU_sub, hU_const⟩ := locally_constant_sigma_on_lambdaSet hx_lam
    refine mem_interior.mpr ⟨U, fun y hy ↦ mem_maxStratum_iff.mpr
      ⟨ne_zero_of_mem_lambdaSet (hU_sub hy), ?_⟩, hU_open, hxU⟩
    rw [sigmaMax_eq_sigma_of_mem_lambdaSet (hU_sub hy), hU_const y hy,
      ← sigmaMax_eq_sigma_of_mem_lambdaSet hx_lam, (mem_maxStratum_iff.mp hx).2]

theorem boundaryStratum_eq_sdiff_lambdaSet (h : ℕ) :
    boundaryStratum (n := n) h = minStratum h \ lambdaSet := by
  ext x; constructor
  · rintro ⟨hx_fr, hx_m⟩
    exact ⟨hx_m, fun hlam ↦ hx_fr.2 ((mem_interior_minStratum_iff hx_m).mpr hlam)⟩
  · rintro ⟨hx_m, hx_nlam⟩
    exact ⟨⟨subset_closure hx_m, fun hx_int ↦
      hx_nlam ((mem_interior_minStratum_iff hx_m).mp hx_int)⟩, hx_m⟩

theorem maxBoundaryStratum_eq_sdiff_lambdaSet (h : ℕ) :
    maxBoundaryStratum (n := n) h = maxStratum h \ lambdaSet := by
  ext x; constructor
  · rintro ⟨hx_fr, hx_m⟩
    exact ⟨hx_m, fun hlam ↦ hx_fr.2 ((mem_interior_maxStratum_iff hx_m).mpr hlam)⟩
  · rintro ⟨hx_m, hx_nlam⟩
    exact ⟨⟨subset_closure hx_m, fun hx_int ↦
      hx_nlam ((mem_interior_maxStratum_iff hx_m).mp hx_int)⟩, hx_m⟩

/-- **Lemma `\ref{locally coincide}` (`main.tex` L521–544)**: for every
`x ∈ N_h = boundaryStratum h`, there exists `δ > 0` such that every
`x' ∈ B_δ(x) ∩ frontier (minStratum h)` lies in `N_h`. -/
theorem frontier_minStratum_locally_subset_boundaryStratum {h : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ boundaryStratum h) :
    ∃ δ > 0, ∀ x' ∈ Metric.ball x δ ∩ frontier (minStratum h), x' ∈ boundaryStratum h := by
  obtain ⟨r₀, hr₀, hball⟩ := sigmaMin_le_sigmaMin_of_mem_ball x
  have hxm := (mem_boundaryStratum_iff.mp hx).2
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr (mem_minStratum_iff.mp hxm).1
  let δ := min r₀ ‖x‖
  refine ⟨δ, lt_min hr₀ hnorm_pos, fun x' ⟨hx'_ball, hx'_fr⟩ ↦ ⟨hx'_fr, ?_⟩⟩
  have hx'_nz : x' ≠ 0 := by
    intro h0
    have hd : dist x' x < ‖x‖ := (Metric.mem_ball.mp hx'_ball).trans_le (min_le_right _ _)
    rw [h0, dist_zero_left] at hd; exact lt_irrefl _ hd
  refine mem_minStratum_iff.mpr ⟨hx'_nz, ?_⟩
  have hle : sigmaMin x ≤ sigmaMin x' :=
    (hball x' (Metric.ball_subset_ball (min_le_left _ _) hx'_ball)).1
  rw [(mem_minStratum_iff.mp hxm).2] at hle
  have hnot_gt : ¬ h < sigmaMin x' := by
    intro hgt
    obtain ⟨r', hr', hopen⟩ := Metric.isOpen_iff.mp (isOpen_upperOpenSet h) x'
      (mem_upperOpenSet_iff.mpr hgt)
    obtain ⟨y, hy_mem, hy_dist⟩ := Metric.mem_closure_iff.mp hx'_fr.1 r' hr'
    have hy_gt : h < sigmaMin y :=
      mem_upperOpenSet_iff.mp (hopen (by rwa [Metric.mem_ball, dist_comm]))
    rw [(mem_minStratum_iff.mp hy_mem).2] at hy_gt; exact lt_irrefl h hy_gt
  omega

/-- Dual local coincidence for `maxBoundaryStratum h = frontier (maxStratum h) ∩ maxStratum h`. -/
theorem frontier_maxStratum_locally_subset_maxBoundaryStratum {h : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ maxBoundaryStratum h) :
    ∃ δ > 0, ∀ x' ∈ Metric.ball x δ ∩ frontier (maxStratum h), x' ∈ maxBoundaryStratum h := by
  obtain ⟨r₀, hr₀, hball⟩ := sigmaMin_le_sigmaMin_of_mem_ball x
  have hxm := (mem_maxBoundaryStratum_iff.mp hx).2
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr (mem_maxStratum_iff.mp hxm).1
  let δ := min r₀ ‖x‖
  refine ⟨δ, lt_min hr₀ hnorm_pos, fun x' ⟨hx'_ball, hx'_fr⟩ ↦ ⟨hx'_fr, ?_⟩⟩
  have hx'_nz : x' ≠ 0 := by
    intro h0
    have hd : dist x' x < ‖x‖ := (Metric.mem_ball.mp hx'_ball).trans_le (min_le_right _ _)
    rw [h0, dist_zero_left] at hd; exact lt_irrefl _ hd
  refine mem_maxStratum_iff.mpr ⟨hx'_nz, ?_⟩
  have hle : sigmaMax x' ≤ sigmaMax x :=
    (hball x' (Metric.ball_subset_ball (min_le_left _ _) hx'_ball)).2
  rw [(mem_maxStratum_iff.mp hxm).2] at hle
  have hnot_lt : ¬ sigmaMax x' < h := by
    intro hlt
    obtain ⟨r', hr', hopen⟩ := Metric.isOpen_iff.mp (isOpen_lowerOpenSet h) x'
      (mem_lowerOpenSet_iff.mpr hlt)
    obtain ⟨y, hy_mem, hy_dist⟩ := Metric.mem_closure_iff.mp hx'_fr.1 r' hr'
    have hy_lt : sigmaMax y < h :=
      mem_lowerOpenSet_iff.mp (hopen (by rwa [Metric.mem_ball, dist_comm]))
    rw [(mem_maxStratum_iff.mp hy_mem).2] at hy_lt; exact lt_irrefl h hy_lt
  omega

/-- Explicit zero-coordinate characterization of `boundaryStratum h` (`main.tex` L505–517):
`x ∈ N_h` iff `x ∈ m_h` and there exists `i` with either `x_{i-1} = x_i = 0` or
`x_i = 0 ∧ 0 ≤ δ_i δ_{i+1} x_{i+1} x_{i-1}`. -/
theorem mem_boundaryStratum_iff_exists_zero {h : ℕ} {x : Fin n → ℝ} :
    x ∈ boundaryStratum h ↔
      x ∈ minStratum h ∧ ∃ i : Fin n, x i = 0 ∧
        (x (ODE.cyclicPrev i) = 0 ∨
          0 ≤ feedbackSign i * feedbackSign (ODE.cyclicNext i) *
            x (ODE.cyclicNext i) * x (ODE.cyclicPrev i)) := by
  rw [boundaryStratum_eq_sdiff_lambdaSet]
  simp only [Set.mem_sdiff, mem_lambdaSet_iff, not_forall, not_lt]
  refine and_congr_right fun _ ↦ exists_congr fun i ↦ ?_
  constructor
  · rintro ⟨hi, hge⟩; exact ⟨hi, Or.inr hge⟩
  · rintro ⟨hi, hp | hge⟩
    · refine ⟨hi, ?_⟩; rw [hp, mul_zero]
    · exact ⟨hi, hge⟩

end LevelStrata

section ZeroCountAndActiveZeros

/-- Number of zero coordinates of `x : Fin n → ℝ`. -/
noncomputable def zeroCount {n : ℕ} (x : Fin n → ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ x i = 0).card

theorem zeroCount_def {n : ℕ} (x : Fin n → ℝ) :
    zeroCount x = (Finset.univ.filter fun i : Fin n ↦ x i = 0).card := (rfl)

theorem zeroCount_eq_zero_iff {n : ℕ} {x : Fin n → ℝ} : zeroCount x = 0 ↔ x ∈ nonZeroSet := by
  rw [zeroCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp [mem_nonZeroSet_iff]

theorem one_le_zeroCount_of_notMem_nonZeroSet {n : ℕ} {x : Fin n → ℝ} (hx : x ∉ nonZeroSet) :
    1 ≤ zeroCount x :=
  Nat.pos_of_ne_zero fun h ↦ hx (zeroCount_eq_zero_iff.mp h)

theorem zeroCount_neg {n : ℕ} (x : Fin n → ℝ) : zeroCount (-x) = zeroCount x := by
  simp [zeroCount_def]

theorem zeroCount_comp_reversePerm {n : ℕ} (x : Fin n → ℝ) :
    zeroCount (x ∘ reversePerm n) = zeroCount x := by
  rw [zeroCount_def, zeroCount_def]
  refine Finset.card_bij (fun i _ ↦ reversePerm n i) ?_ ?_ ?_
  · intro i hi; simpa using hi
  · intro a _ b _ h; exact (reversePerm n).injective h
  · intro j hj; exact ⟨reversePerm n j, by simpa using hj, by simp⟩

/-- Upper semicontinuity of zero count (`x' → x ⇒ zeroCount x' ≤ zeroCount x`). -/
theorem zeroCount_le_of_mem_ball {n : ℕ} (x : Fin n → ℝ) :
    ∃ δ > 0, ∀ x' ∈ Metric.ball x δ, zeroCount x' ≤ zeroCount x := by
  obtain ⟨δ, hδ, hpres⟩ := exists_ball_preservesNonzeroSigns x
  refine ⟨δ, hδ, fun x' hx' ↦ ?_⟩
  rw [zeroCount_def, zeroCount_def]
  refine Finset.card_le_card fun i hi ↦ ?_
  rw [Finset.mem_filter] at hi ⊢
  refine ⟨Finset.mem_univ i, ?_⟩
  by_contra hnz
  have hp := (hpres x' hx').apply hnz
  rw [hi.2, mul_zero] at hp; exact lt_irrefl _ hp

variable {n : ℕ} [NeZero n]

/-- Exact zero-count stratification of $m_h$:
- $q = 0$: $\mathrm{Int}\, m_h$ (i.e., $m_h \cap \Lambda$),
- $q \ge 1$: $\{x \in N_h \mid \mathrm{zeroCount}(x) = q\}$. -/
noncomputable def zeroCountStratum (h q : ℕ) : Set (Fin n → ℝ) :=
  if q = 0 then interior (minStratum h)
  else {x ∈ boundaryStratum h | zeroCount x = q}

theorem zeroCountStratum_def (h q : ℕ) :
    zeroCountStratum (n := n) h q =
      if q = 0 then interior (minStratum h)
      else {x ∈ boundaryStratum h | zeroCount x = q} := (rfl)

theorem zeroCountStratum_zero (h : ℕ) :
    zeroCountStratum (n := n) h 0 = interior (minStratum h) := by
  simp [zeroCountStratum_def]

theorem zeroCountStratum_of_pos (h : ℕ) {q : ℕ} (hq : 0 < q) :
    zeroCountStratum (n := n) h q = {x ∈ boundaryStratum h | zeroCount x = q} := by
  simp [zeroCountStratum_def, hq.ne']

/-- Dual zero-count stratification of $M_h$. -/
noncomputable def zeroCountMaxStratum (h q : ℕ) : Set (Fin n → ℝ) :=
  if q = 0 then interior (maxStratum h)
  else {x ∈ maxBoundaryStratum h | zeroCount x = q}

theorem zeroCountMaxStratum_def (h q : ℕ) :
    zeroCountMaxStratum (n := n) h q =
      if q = 0 then interior (maxStratum h)
      else {x ∈ maxBoundaryStratum h | zeroCount x = q} := (rfl)

theorem zeroCountMaxStratum_zero (h : ℕ) :
    zeroCountMaxStratum (n := n) h 0 = interior (maxStratum h) := by
  simp [zeroCountMaxStratum_def]

theorem zeroCountMaxStratum_of_pos (h : ℕ) {q : ℕ} (hq : 0 < q) :
    zeroCountMaxStratum (n := n) h q = {x ∈ maxBoundaryStratum h | zeroCount x = q} := by
  simp [zeroCountMaxStratum_def, hq.ne']

/-- The paper's verbatim printed formula $N_{h,q}$ (`main.tex` L549–565) for all `h, q : ℕ`,
used to formulate the counterexample in `Counterexamples.lean`. -/
noncomputable def printedStratum (h q : ℕ) : Set (Fin n → ℝ) :=
  if q = 0 then interior (minStratum h)
  else if q < tildeN n - h - 1 then
    {x ∈ minStratum h |
      (∀ p < q, x ∉ printedStratum h p) ∧
      ∀ i : Fin n, (∀ m ≤ q, x (cyclicAdd i m) = 0) →
        if i.val + q + 2 ≤ n then x (ODE.cyclicPrev i) * x (cyclicAdd i (q + 1)) < 0
        else 0 < x (ODE.cyclicPrev i) * x (cyclicAdd i (q + 1))}
  else
    boundaryStratum h \ ⋃ p ∈ Finset.Ico 1 (tildeN n - h - 1), printedStratum h p
termination_by q
decreasing_by
  · omega
  · simp_all only [Finset.mem_Ico]
    omega

theorem printedStratum_def (h q : ℕ) :
    printedStratum (n := n) h q =
      if q = 0 then interior (minStratum h)
      else if q < tildeN n - h - 1 then
        {x ∈ minStratum h |
          (∀ p < q, x ∉ printedStratum h p) ∧
          ∀ i : Fin n, (∀ m ≤ q, x (cyclicAdd i m) = 0) →
            if i.val + q + 2 ≤ n then x (ODE.cyclicPrev i) * x (cyclicAdd i (q + 1)) < 0
            else 0 < x (ODE.cyclicPrev i) * x (cyclicAdd i (q + 1))}
      else boundaryStratum h \ ⋃ p ∈ Finset.Ico 1 (tildeN n - h - 1), printedStratum h p := by
  conv_lhs => rw [printedStratum]

theorem printedStratum_zero (h : ℕ) :
    printedStratum (n := n) h 0 = interior (minStratum h) := by
  rw [printedStratum_def]; simp

/-- Active zero set $I_x$ (`main.tex` L577–594) for forward boundary entry into
$\mathrm{Int}\, m_h$. -/
noncomputable def activeZeroSet (x : Fin n → ℝ) : Set (Fin n) :=
  {i : Fin n |
    x (ODE.cyclicPrev i) ≠ 0 ∧ x i = 0 ∧
      0 ≤ feedbackSign i * feedbackSign (ODE.cyclicNext i) *
        x (ODE.cyclicNext i) * x (ODE.cyclicPrev i)}

theorem activeZeroSet_def (x : Fin n → ℝ) :
    activeZeroSet x =
      {i : Fin n |
        x (ODE.cyclicPrev i) ≠ 0 ∧ x i = 0 ∧
          0 ≤ feedbackSign i * feedbackSign (ODE.cyclicNext i) *
            x (ODE.cyclicNext i) * x (ODE.cyclicPrev i)} := (rfl)

@[simp, grind =]
theorem mem_activeZeroSet_iff {x : Fin n → ℝ} {i : Fin n} :
    i ∈ activeZeroSet x ↔
      x (ODE.cyclicPrev i) ≠ 0 ∧ x i = 0 ∧
        0 ≤ feedbackSign i * feedbackSign (ODE.cyclicNext i) *
          x (ODE.cyclicNext i) * x (ODE.cyclicPrev i) := Iff.rfl

/-- Active zero set $I_x^M$ for backward boundary exit from $\mathrm{Int}\, M_h$. -/
noncomputable def activeZeroSetMax (x : Fin n → ℝ) : Set (Fin n) :=
  {i : Fin n |
    x (ODE.cyclicNext i) ≠ 0 ∧ x i = 0 ∧
      0 ≤ feedbackSign i * feedbackSign (ODE.cyclicNext i) *
        x (ODE.cyclicNext i) * x (ODE.cyclicPrev i)}

theorem activeZeroSetMax_def (x : Fin n → ℝ) :
    activeZeroSetMax x =
      {i : Fin n |
        x (ODE.cyclicNext i) ≠ 0 ∧ x i = 0 ∧
          0 ≤ feedbackSign i * feedbackSign (ODE.cyclicNext i) *
            x (ODE.cyclicNext i) * x (ODE.cyclicPrev i)} := (rfl)

@[simp, grind =]
theorem mem_activeZeroSetMax_iff {x : Fin n → ℝ} {i : Fin n} :
    i ∈ activeZeroSetMax x ↔
      x (ODE.cyclicNext i) ≠ 0 ∧ x i = 0 ∧
        0 ≤ feedbackSign i * feedbackSign (ODE.cyclicNext i) *
          x (ODE.cyclicNext i) * x (ODE.cyclicPrev i) := Iff.rfl

theorem mem_activeZeroSetMax_iff_reversePerm {x : Fin n → ℝ} {i : Fin n} :
    i ∈ activeZeroSetMax x ↔ reversePerm n i ∈ activeZeroSet (x ∘ reversePerm n) := by
  simp only [mem_activeZeroSetMax_iff, mem_activeZeroSet_iff, Function.comp_apply,
    reversePerm_cyclicPrev, reversePerm_cyclicNext, reversePerm_reversePerm]
  have h1 : feedbackSign (reversePerm n i) = feedbackSign (ODE.cyclicNext i) :=
    feedbackSign_reversePerm i
  have h2 : feedbackSign (ODE.cyclicNext (reversePerm n i)) = feedbackSign i :=
    feedbackSign_cyclicNext_reversePerm i
  rw [h1, h2]
  have hrew : feedbackSign (ODE.cyclicNext i) * feedbackSign i *
      x (ODE.cyclicPrev i) * x (ODE.cyclicNext i) =
      feedbackSign i * feedbackSign (ODE.cyclicNext i) *
        x (ODE.cyclicNext i) * x (ODE.cyclicPrev i) := by ring
  rw [hrew]

/-- Every `x ∉ Λ` with `x ≠ 0` (in particular every `x ∈ N_h`) has `activeZeroSet x` nonempty. -/
theorem activeZeroSet_nonempty_of_ne_zero_notMem_lambdaSet {x : Fin n → ℝ}
    (hx_nz : x ≠ 0) (hx_not : x ∉ lambdaSet) : (activeZeroSet x).Nonempty := by
  rw [mem_lambdaSet_iff] at hx_not; push Not at hx_not
  obtain ⟨i₀, hi₀_zero, hi₀_nonneg⟩ := hx_not
  obtain ⟨j₀, hj₀_nz⟩ := Function.ne_iff.mp hx_nz
  by_cases hp : x (ODE.cyclicPrev i₀) = 0
  · obtain ⟨m₀, hm₀⟩ := exists_iterate_cyclicPrev i₀ j₀
    let P : ℕ → Prop := fun m ↦ x (ODE.cyclicPrev^[m] i₀) ≠ 0
    classical
    have hex_m : ∃ m : ℕ, P m := ⟨m₀, by dsimp [P]; rw [hm₀]; exact hj₀_nz⟩
    let m_min := Nat.find hex_m
    have hm_pos : 2 ≤ m_min := by
      by_contra hlt2
      have h01 : m_min = 0 ∨ m_min = 1 := by omega
      rcases h01 with h0 | h1
      · have hspec : P m_min := Nat.find_spec hex_m; rw [h0] at hspec; exact hspec hi₀_zero
      · have hspec : P m_min := Nat.find_spec hex_m; rw [h1] at hspec; exact hspec hp
    have hm1_zero : x (ODE.cyclicPrev^[m_min - 1] i₀) = 0 := by
      by_contra hnz; exact Nat.find_min hex_m (by omega : m_min - 1 < m_min) hnz
    have hm2_zero : x (ODE.cyclicPrev^[m_min - 2] i₀) = 0 := by
      by_contra hnz; exact Nat.find_min hex_m (by omega : m_min - 2 < m_min) hnz
    let k := ODE.cyclicPrev^[m_min - 1] i₀
    have hk_prev : ODE.cyclicPrev k = ODE.cyclicPrev^[m_min] i₀ := by
      dsimp [k]; rw [← Function.iterate_succ_apply' ODE.cyclicPrev (m_min - 1) i₀]
      congr 1; omega
    have hk_next : ODE.cyclicNext k = ODE.cyclicPrev^[m_min - 2] i₀ := by
      dsimp [k]; have hstep : m_min - 1 = (m_min - 2) + 1 := by omega
      rw [hstep, Function.iterate_succ_apply', ODE.cyclicNext_cyclicPrev]
    refine ⟨k, mem_activeZeroSet_iff.mpr ⟨?_, hm1_zero, ?_⟩⟩
    · rw [hk_prev]; exact Nat.find_spec hex_m
    · rw [hk_next, hm2_zero, mul_zero, zero_mul]
  · exact ⟨i₀, mem_activeZeroSet_iff.mpr ⟨hp, hi₀_zero, hi₀_nonneg⟩⟩

theorem activeZeroSet_nonempty_of_mem_boundaryStratum {h : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ boundaryStratum h) : (activeZeroSet x).Nonempty := by
  rw [boundaryStratum_eq_sdiff_lambdaSet] at hx
  exact activeZeroSet_nonempty_of_ne_zero_notMem_lambdaSet (mem_minStratum_iff.mp hx.1).1 hx.2

theorem activeZeroSetMax_nonempty_of_ne_zero_notMem_lambdaSet {x : Fin n → ℝ}
    (hx_nz : x ≠ 0) (hx_not : x ∉ lambdaSet) : (activeZeroSetMax x).Nonempty := by
  have hrev_nz : (x ∘ reversePerm n) ≠ 0 := fun h ↦ by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx_nz
    have hcomp : x (reversePerm n (reversePerm n j)) = 0 := congrFun h (reversePerm n j)
    rw [reversePerm_reversePerm] at hcomp; exact hj hcomp
  have hrev_not : (x ∘ reversePerm n) ∉ lambdaSet :=
    fun h ↦ hx_not (mem_lambdaSet_comp_reversePerm_iff.mp h)
  obtain ⟨k, hk⟩ := activeZeroSet_nonempty_of_ne_zero_notMem_lambdaSet hrev_nz hrev_not
  refine ⟨reversePerm n k, mem_activeZeroSetMax_iff_reversePerm.mpr ?_⟩
  simpa using hk

theorem activeZeroSetMax_nonempty_of_mem_maxBoundaryStratum {h : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ maxBoundaryStratum h) : (activeZeroSetMax x).Nonempty := by
  rw [maxBoundaryStratum_eq_sdiff_lambdaSet] at hx
  exact activeZeroSetMax_nonempty_of_ne_zero_notMem_lambdaSet (mem_maxStratum_iff.mp hx.1).1 hx.2

/-- **Repaired Lemma `\ref{lem Ix cap Ix not nothing}` (`main.tex` L596–616)**: for `q ≥ 1` and
`x ∈ zeroCountStratum h q`, there exists `δ > 0` such that every
`x' ∈ Metric.ball x δ ∩ zeroCountStratum h q` satisfies `activeZeroSet x' = activeZeroSet x` and
in particular `(activeZeroSet x ∩ activeZeroSet x').Nonempty`. -/
theorem activeZeroSet_inter_nonempty_on_zeroCountStratum {h q : ℕ} (hq : 1 ≤ q)
    {x : Fin n → ℝ} (hx : x ∈ zeroCountStratum h q) :
    ∃ δ > 0, ∀ x' ∈ Metric.ball x δ ∩ zeroCountStratum h q,
      activeZeroSet x' = activeZeroSet x ∧ (activeZeroSet x ∩ activeZeroSet x').Nonempty := by
  classical
  have hx' : x ∈ boundaryStratum h ∧ zeroCount x = q := by
    rwa [zeroCountStratum_of_pos h (by omega)] at hx
  obtain ⟨δ, hδ, hpres⟩ := exists_ball_preservesNonzeroSigns x
  refine ⟨δ, hδ, fun x' ⟨hx'_ball, hx'_str⟩ ↦ ?_⟩
  have hx'_str' : x' ∈ boundaryStratum h ∧ zeroCount x' = q := by
    rwa [zeroCountStratum_of_pos h (by omega)] at hx'_str
  have hpres' : PreservesNonzeroSigns x x' := hpres x' hx'_ball
  let Z : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ x j = 0
  let Z' : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ x' j = 0
  have hZ_sub : Z' ⊆ Z := fun j hj ↦ by
    simp only [Z, Z', Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    by_contra hxj
    have hp := hpres'.apply hxj
    rw [hj, mul_zero] at hp
    exact lt_irrefl _ hp
  have hZ_eq : Z' = Z :=
    Finset.eq_of_subset_of_card_le hZ_sub (by change zeroCount x ≤ zeroCount x'; omega)
  have hzero_iff : ∀ j : Fin n, x' j = 0 ↔ x j = 0 := fun j ↦ by
    have hj : j ∈ Z' ↔ j ∈ Z := by rw [hZ_eq]
    simpa [Z, Z'] using hj
  have hact_eq : activeZeroSet x' = activeZeroSet x := by
    ext i
    simp only [mem_activeZeroSet_iff]
    refine and_congr (not_congr (hzero_iff (ODE.cyclicPrev i)))
      (and_congr (hzero_iff i) ?_)
    by_cases hp : x (ODE.cyclicPrev i) = 0
    · have hp' : x' (ODE.cyclicPrev i) = 0 := (hzero_iff _).mpr hp
      simp [hp, hp']
    · have hpos_p : 0 < x (ODE.cyclicPrev i) * x' (ODE.cyclicPrev i) := hpres'.apply hp
      by_cases hn : x (ODE.cyclicNext i) = 0
      · have hn' : x' (ODE.cyclicNext i) = 0 := (hzero_iff _).mpr hn
        simp [hn, hn']
      · have hpos_n : 0 < x (ODE.cyclicNext i) * x' (ODE.cyclicNext i) := hpres'.apply hn
        have hpx'_nz : x' (ODE.cyclicPrev i) ≠ 0 :=
          (not_congr (hzero_iff (ODE.cyclicPrev i))).mpr hp
        have hnx'_nz : x' (ODE.cyclicNext i) ≠ 0 :=
          (not_congr (hzero_iff (ODE.cyclicNext i))).mpr hn
        have hmul :
            (x (ODE.cyclicNext i) * x' (ODE.cyclicNext i)) *
              (x (ODE.cyclicPrev i) * x' (ODE.cyclicPrev i)) *
              (feedbackSign i * feedbackSign (ODE.cyclicNext i) *
                x' (ODE.cyclicNext i) * x' (ODE.cyclicPrev i)) =
            (x' (ODE.cyclicNext i) ^ 2 * x' (ODE.cyclicPrev i) ^ 2) *
              (feedbackSign i * feedbackSign (ODE.cyclicNext i) *
                x (ODE.cyclicNext i) * x (ODE.cyclicPrev i)) := by ring
        have hp1 : 0 < (x (ODE.cyclicNext i) * x' (ODE.cyclicNext i)) *
            (x (ODE.cyclicPrev i) * x' (ODE.cyclicPrev i)) := mul_pos hpos_n hpos_p
        have hp2 : 0 < x' (ODE.cyclicNext i) ^ 2 * x' (ODE.cyclicPrev i) ^ 2 :=
          mul_pos (sq_pos_of_ne_zero hnx'_nz) (sq_pos_of_ne_zero hpx'_nz)
        constructor <;> intro hnonneg
        · have hr := mul_nonneg hp1.le hnonneg
          rw [hmul] at hr
          exact nonneg_of_mul_nonneg_right hr hp2
        · have hr := mul_nonneg hp2.le hnonneg
          rw [← hmul] at hr
          exact nonneg_of_mul_nonneg_right hr hp1
  refine ⟨hact_eq, ?_⟩
  rw [hact_eq, Set.inter_self]
  exact activeZeroSet_nonempty_of_mem_boundaryStratum hx'.1

end ZeroCountAndActiveZeros

section Witnesses

/-- Positive witness for `boundaryStratum 1` (`sigmaMin x = 1 < sigmaMax x = 3`) and
`activeZeroSet` on `Fin 3 → ℝ`: `x = ![1, 0, 1]` has `1 ∈ activeZeroSet x`. -/
theorem exists_mem_boundaryStratum_finThree :
    ∃ x : Fin 3 → ℝ, x ∈ boundaryStratum 1 ∧ sigmaMax x = 3 ∧ (1 : Fin 3) ∈ activeZeroSet x := by
  let x : Fin 3 → ℝ := ![1, 0, 1]
  have hx_nz : x ≠ 0 := fun h ↦ by have h0 := congrFun h 0; norm_num [x] at h0
  have hx_not : x ∉ lambdaSet := fun h ↦ by
    have hbad := mem_lambdaSet_iff.mp h 1 rfl
    rw [show ODE.cyclicNext (1 : Fin 3) = 2 by decide,
      show ODE.cyclicPrev (1 : Fin 3) = 0 by decide,
      feedbackSign_of_ne_zero (by decide), feedbackSign_of_ne_zero (by decide)] at hbad
    norm_num [x] at hbad
  have hx_sz := single_zero_perturbation hx_nz (i := (1 : Fin 3)) rfl
    (fun j hj ↦ by fin_cases j <;> simp_all [x]) hx_not
  let yPos : Fin 3 → ℝ := ![1, 1, 1]
  have hyPos_sig : sigma yPos = 1 := sigma_ones_finThree
  have hyPos_min : sigma yPos = sigmaMin x := by
    refine (hx_sz.2 yPos (by simp [yPos]) fun j hj ↦ ?_).2.1.mpr ?_
    · fin_cases j <;> simp_all [yPos, x]
    · rw [show ODE.cyclicPrev (1 : Fin 3) = 0 by decide, feedbackSign_of_ne_zero (by decide)]
      norm_num [yPos, x]
  have hmin1 : sigmaMin x = 1 := by omega
  have hmax3 : sigmaMax x = 3 := by omega
  have hmem_b : x ∈ boundaryStratum 1 := by
    rw [boundaryStratum_eq_sdiff_lambdaSet]
    exact ⟨mem_minStratum_iff.mpr ⟨hx_nz, hmin1⟩, hx_not⟩
  have hact : (1 : Fin 3) ∈ activeZeroSet x := by
    rw [mem_activeZeroSet_iff, show ODE.cyclicPrev (1 : Fin 3) = 0 by decide,
      show ODE.cyclicNext (1 : Fin 3) = 2 by decide, feedbackSign_of_ne_zero (by decide),
      feedbackSign_of_ne_zero (by decide)]
    norm_num [x]
  exact ⟨x, hmem_b, hmax3, hact⟩

/-- Negative witness for `boundaryStratum`: `y = ![1, 1, 1] ∈ interior (minStratum 1)`, hence
`y ∉ boundaryStratum 1`. -/
theorem exists_notMem_boundaryStratum_finThree :
    ∃ y : Fin 3 → ℝ, y ∈ interior (minStratum 1) ∧ y ∉ boundaryStratum 1 := by
  let y : Fin 3 → ℝ := ![1, 1, 1]
  have hy_O : y ∈ nonZeroSet := mem_nonZeroSet_iff.mpr fun i ↦ by fin_cases i <;> simp [y]
  have hy_lam : y ∈ lambdaSet := nonZeroSet_subset_lambdaSet hy_O
  have hy_m : y ∈ minStratum 1 := mem_minStratum_iff.mpr ⟨ne_zero_of_mem_lambdaSet hy_lam, by
    rw [sigmaMin_eq_sigma_of_mem_lambdaSet hy_lam, sigma_ones_finThree]⟩
  have hy_int : y ∈ interior (minStratum 1) := (mem_interior_minStratum_iff hy_m).mpr hy_lam
  exact ⟨y, hy_int, fun h ↦ (mem_boundaryStratum_iff.mp h).1.2 hy_int⟩

end Witnesses

end Papers.arxiv_2401_08137
