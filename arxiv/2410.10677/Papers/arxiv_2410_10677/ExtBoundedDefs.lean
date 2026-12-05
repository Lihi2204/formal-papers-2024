module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anil Kumar Karn and Arindam Mandal,
   "A generalization of Lipschitz mappings", arXiv:2410.10677 (v1),
   https://arxiv.org/abs/2410.10677v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Topology.MetricSpace.LipschitzSeminorm

/-!
# Extensively Bounded Mappings: Core Definitions, Metric, and Banach Space Structure

This module formalizes the foundational definitions, metric $d_e$, completeness, normed-space
structure, and composition calculus for extensively bounded mappings from Section 3 and
Subsection 4.2 of Anil Kumar Karn and Arindam Mandal, *A generalization of Lipschitz mappings*,
`arXiv:2410.10677v1` (`merge.tex`, lines 271–310 and 476–482).

Given metric spaces $M$ and $N$ with distinguished basepoints $o_M \in M$ and $o_N \in N$, a map
$f : M \to N$ is *extensively bounded* (`IsExtBounded o_M o_N f`) if there exists $k > 0$ such
that $d(f(x), o_N) \le k\,d(x, o_M)$ for all $x \in M$. On `ExtBoundedMap M o_M N o_N`
($E(M, N)$), the optimal pairwise growth constant defines a metric $d_e$ that is complete whenever
$N$ is complete, and induces a Banach-space norm $\|f\|_e = d_e(f, 0)$ when $N = Y$ is a real
Banach space.

## Main declarations

* `Papers.arxiv_2410_10677.IsExtBounded`: extensively bounded predicate relative to distinguished
  basepoints `o_M` and `o_N`.
* `Papers.arxiv_2410_10677.ExtBoundedMap`: bundled type $E(M, N)$ of extensively bounded maps
  with `FunLike`, identity `ExtBoundedMap.id`, and composition `ExtBoundedMap.comp`.
* `Papers.arxiv_2410_10677.ExtBoundedMap.instMetricSpace`,
  `Papers.arxiv_2410_10677.ExtBoundedMap.dist_eq_sSup`,
  `Papers.arxiv_2410_10677.ExtBoundedMap.instCompleteSpace`: the metric $d_e$ on $E(M, N)$ and
  its completeness when $N$ is complete.
* `Papers.arxiv_2410_10677.ExtBoundedMap.instNormedAddCommGroup`,
  `Papers.arxiv_2410_10677.ExtBoundedMap.instNormedSpace`,
  `Papers.arxiv_2410_10677.ExtBoundedMap.norm_eq_sSup`,
  `Papers.arxiv_2410_10677.ExtBoundedMap.norm_comp_le`,
  `Papers.arxiv_2410_10677.ExtBoundedMap.norm_id`: Banach-space structure and composition algebra
  on $E(M, Y)$.

## Source correspondence

* Definition 3.1 (`merge.tex`, lines 271–273) — `IsExtBounded`, `ExtBoundedMap`.
* Theorem 3.2 (`\label{E.S  is B.sp}`, `merge.tex`, lines 274–310) —
  `ExtBoundedMap.instMetricSpace`, `ExtBoundedMap.dist_eq_sSup`,
  `ExtBoundedMap.instCompleteSpace`, `ExtBoundedMap.instNormedAddCommGroup`,
  `ExtBoundedMap.instNormedSpace`.
* Subsection 4.2 composition laws (`merge.tex`, lines 476–482) — `ExtBoundedMap.norm_comp_le`,
  `ExtBoundedMap.add_comp`, `ExtBoundedMap.smul_comp`, `ExtBoundedMap.norm_id`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_10677

open Filter Metric Set
open scoped NNReal Topology

universe u v w

section IsExtBounded

variable {M : Type u} [MetricSpace M] {N : Type v} [MetricSpace N]

/-- A mapping `f : M → N` between metric spaces with distinguished basepoints `o_M : M` and
`o_N : N` is *extensively bounded* if there exists `k > 0` such that
`dist (f x) o_N ≤ k * dist x o_M` for every `x : M`. -/
def IsExtBounded (o_M : M) (o_N : N) (f : M → N) : Prop :=
  ∃ k : ℝ, 0 < k ∧ ∀ x : M, dist (f x) o_N ≤ k * dist x o_M

/-- Explicit equational unfolding of `IsExtBounded`. -/
lemma isExtBounded_def (o_M : M) (o_N : N) (f : M → N) :
    IsExtBounded o_M o_N f = (∃ k : ℝ, 0 < k ∧ ∀ x : M, dist (f x) o_N ≤ k * dist x o_M) := rfl

@[simp, grind =]
lemma isExtBounded_iff {o_M : M} {o_N : N} {f : M → N} :
    IsExtBounded o_M o_N f ↔ ∃ k : ℝ, 0 < k ∧ ∀ x : M, dist (f x) o_N ≤ k * dist x o_M := Iff.rfl

/-- Equivalent characterization of `IsExtBounded` allowing a nonnegative constant `0 ≤ k`. -/
theorem isExtBounded_iff_exists_nonneg {o_M : M} {o_N : N} {f : M → N} :
    IsExtBounded o_M o_N f ↔ ∃ k : ℝ, 0 ≤ k ∧ ∀ x : M, dist (f x) o_N ≤ k * dist x o_M := by
  refine ⟨fun ⟨k, hk, h⟩ ↦ ⟨k, hk.le, h⟩, fun ⟨k, hk, h⟩ ↦ ⟨k + 1, by linarith, fun x ↦ ?_⟩⟩
  exact (h x).trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)

/-- Every extensively bounded mapping sends `o_M` to `o_N`. -/
theorem IsExtBounded.map_basepoint {o_M : M} {o_N : N} {f : M → N}
    (hf : IsExtBounded o_M o_N f) : f o_M = o_N := by
  obtain ⟨k, _, hk⟩ := hf
  have h0 := hk o_M
  rw [dist_self, mul_zero] at h0
  exact dist_le_zero.mp h0

/-- The constant map taking the value `o_N` is extensively bounded. -/
theorem isExtBounded_const_basepoint (o_M : M) (o_N : N) : IsExtBounded o_M o_N (fun _ ↦ o_N) :=
  ⟨1, zero_lt_one, fun _ ↦ by simp [dist_nonneg]⟩

/-- The identity map on a pointed metric space is extensively bounded. -/
theorem isExtBounded_id (o_M : M) : IsExtBounded o_M o_M (_root_.id : M → M) :=
  ⟨1, zero_lt_one, fun _ ↦ by simp⟩

/-- Composition of extensively bounded mappings is extensively bounded. -/
theorem IsExtBounded.comp {P : Type w} [MetricSpace P] {o_M : M} {o_N : N} {o_P : P}
    {g : N → P} {f : M → N} (hg : IsExtBounded o_N o_P g) (hf : IsExtBounded o_M o_N f) :
    IsExtBounded o_M o_P (g ∘ f) := by
  obtain ⟨kg, hkg0, hkg⟩ := hg
  obtain ⟨kf, hkf0, hkf⟩ := hf
  refine ⟨kg * kf, mul_pos hkg0 hkf0, fun x ↦ ?_⟩
  exact (hkg (f x)).trans ((mul_le_mul_of_nonneg_left (hkf x) hkg0.le).trans_eq
    (mul_assoc _ _ _).symm)

/-- Every basepoint-preserving globally Lipschitz map between metric spaces is extensively
bounded. -/
theorem isExtBounded_of_isLipschitz {o_M : M} {o_N : N} {f : M → N}
    (hf : IsLipschitz f) (h0 : f o_M = o_N) : IsExtBounded o_M o_N f := by
  obtain ⟨L, hL0, hL⟩ := isLipschitz_iff_exists_real.mp hf
  exact isExtBounded_iff_exists_nonneg.mpr ⟨L, hL0, fun x ↦ by simpa only [h0] using hL x o_M⟩

end IsExtBounded

/-- The space $E(M, N)$ of extensively bounded mappings from a metric space `M` with distinguished
point `o_M` into a metric space `N` with distinguished point `o_N`. -/
structure ExtBoundedMap (M : Type u) [MetricSpace M] (o_M : M)
    (N : Type v) [MetricSpace N] (o_N : N) where
  /-- Underlying function `M → N`. -/
  toFun : M → N
  /-- Certificate that `toFun` is extensively bounded with respect to `o_M` and `o_N`. -/
  isExtBounded : IsExtBounded o_M o_N toFun

namespace ExtBoundedMap

section Constructors

/-- The constant map sending every point of `M` to `o_N`, bundled in `ExtBoundedMap M o_M N o_N`. -/
def constBasepoint (M : Type u) [MetricSpace M] (o_M : M)
    (N : Type v) [MetricSpace N] (o_N : N) : ExtBoundedMap M o_M N o_N :=
  ⟨fun _ ↦ o_N, isExtBounded_const_basepoint o_M o_N⟩

/-- The identity map on `(M, o_M)` as an element of `ExtBoundedMap M o_M M o_M`. -/
def id (M : Type u) [MetricSpace M] (o_M : M) : ExtBoundedMap M o_M M o_M :=
  ⟨_root_.id, isExtBounded_id o_M⟩

end Constructors

section Basic

variable {M : Type u} [MetricSpace M] {o_M : M} {N : Type v} [MetricSpace N] {o_N : N}

/-- `FunLike` coercion sending `T : ExtBoundedMap M o_M N o_N` to `M → N`. -/
instance instFunLike : FunLike (ExtBoundedMap M o_M N o_N) M N where
  coe T := T.toFun
  coe_injective := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by subst h; rfl

@[simp] lemma toFun_eq_coe (T : ExtBoundedMap M o_M N o_N) : T.toFun = T := rfl
@[simp, grind =] lemma coe_mk (f : M → N) (hf : IsExtBounded o_M o_N f) :
    ((⟨f, hf⟩ : ExtBoundedMap M o_M N o_N) : M → N) = f := rfl
@[simp, grind =] lemma mk_apply (f : M → N) (hf : IsExtBounded o_M o_N f) (x : M) :
    (⟨f, hf⟩ : ExtBoundedMap M o_M N o_N) x = f x := rfl

/-- Two extensively bounded maps are equal if and only if they agree at every point. -/
@[ext, grind ext]
theorem ext {T S : ExtBoundedMap M o_M N o_N} (h : ∀ x : M, T x = S x) : T = S :=
  DFunLike.ext T S h

/-- Every `T : ExtBoundedMap M o_M N o_N` maps `o_M` to `o_N`. -/
@[simp] theorem map_basepoint (T : ExtBoundedMap M o_M N o_N) : T o_M = o_N :=
  T.isExtBounded.map_basepoint

@[simp] lemma constBasepoint_apply (x : M) : constBasepoint M o_M N o_N x = o_N := rfl
@[simp] lemma coe_id : ((ExtBoundedMap.id M o_M : ExtBoundedMap M o_M M o_M) : M → M) = _root_.id :=
  rfl
@[simp] lemma id_apply (x : M) : ExtBoundedMap.id M o_M x = x := rfl

/-- Composition of extensively bounded mappings `g : ExtBoundedMap N o_N P o_P` and
`f : ExtBoundedMap M o_M N o_N`. -/
def comp {P : Type w} [MetricSpace P] {o_P : P}
    (g : ExtBoundedMap N o_N P o_P) (f : ExtBoundedMap M o_M N o_N) :
    ExtBoundedMap M o_M P o_P :=
  ⟨g ∘ f, g.isExtBounded.comp f.isExtBounded⟩

@[simp] lemma coe_comp {P : Type w} [MetricSpace P] {o_P : P}
    (g : ExtBoundedMap N o_N P o_P) (f : ExtBoundedMap M o_M N o_N) :
    ((g.comp f : ExtBoundedMap M o_M P o_P) : M → P) = g ∘ f := rfl
@[simp] lemma comp_apply {P : Type w} [MetricSpace P] {o_P : P}
    (g : ExtBoundedMap N o_N P o_P) (f : ExtBoundedMap M o_M N o_N) (x : M) :
    (g.comp f) x = g (f x) := rfl

/-- Associativity of composition of extensively bounded maps. -/
theorem comp_assoc {P : Type w} [MetricSpace P] {o_P : P} {Q : Type*} [MetricSpace Q] {o_Q : Q}
    (h : ExtBoundedMap P o_P Q o_Q) (g : ExtBoundedMap N o_N P o_P)
    (f : ExtBoundedMap M o_M N o_N) : (h.comp g).comp f = h.comp (g.comp f) := rfl

@[simp] theorem id_comp (f : ExtBoundedMap M o_M N o_N) : (ExtBoundedMap.id N o_N).comp f = f := rfl
@[simp] theorem comp_id (f : ExtBoundedMap M o_M N o_N) : f.comp (ExtBoundedMap.id M o_M) = f := rfl

end Basic

section Metric

variable {M : Type u} [MetricSpace M] {o_M : M} {N : Type v} [MetricSpace N] {o_N : N}

/-- The extensively bounded distance $d_e(T, S)$ on `ExtBoundedMap M o_M N o_N`, defined as the
infimum of all nonnegative constants `c` satisfying `dist (T x) (S x) ≤ c * dist x o_M` for every
`x : M`. -/
noncomputable instance instDist : Dist (ExtBoundedMap M o_M N o_N) where
  dist T S := sInf { c : ℝ | 0 ≤ c ∧ ∀ x : M, dist (T x) (S x) ≤ c * dist x o_M }

/-- Explicit equational unfolding of `dist` on `ExtBoundedMap M o_M N o_N`. -/
lemma dist_def (T S : ExtBoundedMap M o_M N o_N) :
    dist T S = sInf { c : ℝ | 0 ≤ c ∧ ∀ x : M, dist (T x) (S x) ≤ c * dist x o_M } := rfl

private lemma distSet_bddBelow (T S : ExtBoundedMap M o_M N o_N) :
    BddBelow { c : ℝ | 0 ≤ c ∧ ∀ x : M, dist (T x) (S x) ≤ c * dist x o_M } :=
  ⟨0, fun _ hc ↦ hc.1⟩

private lemma distSet_nonempty (T S : ExtBoundedMap M o_M N o_N) :
    { c : ℝ | 0 ≤ c ∧ ∀ x : M, dist (T x) (S x) ≤ c * dist x o_M }.Nonempty := by
  obtain ⟨k, hk0, hk⟩ := T.isExtBounded
  obtain ⟨l, hl0, hl⟩ := S.isExtBounded
  refine ⟨k + l, (add_pos hk0 hl0).le, fun x ↦ ?_⟩
  calc dist (T x) (S x)
    _ ≤ dist (T x) o_N + dist o_N (S x) := dist_triangle (T x) o_N (S x)
    _ = dist (T x) o_N + dist (S x) o_N := by rw [dist_comm o_N (S x)]
    _ ≤ k * dist x o_M + l * dist x o_M := add_le_add (hk x) (hl x)
    _ = (k + l) * dist x o_M := (add_mul k l _).symm

/-- Optimal pairwise growth bound: `dist (T x) (S x) ≤ dist T S * dist x o_M` for all `x : M`. -/
theorem dist_apply_le (T S : ExtBoundedMap M o_M N o_N) (x : M) :
    dist (T x) (S x) ≤ dist T S * dist x o_M := by
  by_cases hx : x = o_M
  · rw [hx]; simp
  · have hpos : 0 < dist x o_M := dist_pos.mpr hx
    exact (div_le_iff₀ hpos).mp
      (le_csInf (distSet_nonempty T S) fun c hc ↦ (div_le_iff₀ hpos).mpr (hc.2 x))

/-- Order characterization of $d_e$: for `0 ≤ c`, `dist T S ≤ c` if and only if
`dist (T x) (S x) ≤ c * dist x o_M` for every `x : M`. -/
theorem dist_le_iff {T S : ExtBoundedMap M o_M N o_N} {c : ℝ} (hc : 0 ≤ c) :
    dist T S ≤ c ↔ ∀ x : M, dist (T x) (S x) ≤ c * dist x o_M :=
  ⟨fun h x ↦ (dist_apply_le T S x).trans (mul_le_mul_of_nonneg_right h dist_nonneg),
    fun h ↦ csInf_le (distSet_bddBelow T S) ⟨hc, h⟩⟩

/-- Metric space structure on `ExtBoundedMap M o_M N o_N` induced by $d_e$. -/
noncomputable instance instMetricSpace : MetricSpace (ExtBoundedMap M o_M N o_N) where
  dist_self T := le_antisymm ((dist_le_iff le_rfl).mpr fun _ ↦ by simp)
    (Real.sInf_nonneg fun _ hc ↦ hc.1)
  dist_comm T S := by
    simp only [dist_def]; congr 1; ext c; simp only [mem_ofPred_eq, dist_comm (T _) (S _)]
  dist_triangle T R S := by
    have h0 : 0 ≤ dist T R + dist R S :=
      add_nonneg (Real.sInf_nonneg fun _ hc ↦ hc.1) (Real.sInf_nonneg fun _ hc ↦ hc.1)
    refine (dist_le_iff h0).mpr fun x ↦ ?_
    exact (dist_triangle (T x) (R x) (S x)).trans
      ((add_le_add (dist_apply_le T R x) (dist_apply_le R S x)).trans_eq (add_mul _ _ _).symm)
  eq_of_dist_eq_zero {T S} h := by
    ext x
    have hx := dist_apply_le T S x
    rw [h, zero_mul] at hx
    exact dist_le_zero.mp hx

/-- Difference-quotient lower bound for $d_e$: for `x ≠ o_M`,
`dist (T x) (S x) / dist x o_M ≤ dist T S`. -/
theorem div_dist_le_dist (T S : ExtBoundedMap M o_M N o_N) {x : M} (hx : x ≠ o_M) :
    dist (T x) (S x) / dist x o_M ≤ dist T S :=
  (div_le_iff₀ (dist_pos.mpr hx)).mpr (dist_apply_le T S x)

/-- Supremum formula $d_e(T, S) = \sup_{x \neq o_M} d(T(x), S(x)) / d(x, o_M)$ on
`ExtBoundedMap M o_M N o_N`. -/
theorem dist_eq_sSup (T S : ExtBoundedMap M o_M N o_N) :
    dist T S = sSup { r : ℝ | ∃ x : M, x ≠ o_M ∧ r = dist (T x) (S x) / dist x o_M } := by
  let Q : Set ℝ := { r : ℝ | ∃ x : M, x ≠ o_M ∧ r = dist (T x) (S x) / dist x o_M }
  change dist T S = sSup Q
  by_cases hne_pt : ∃ x : M, x ≠ o_M
  · obtain ⟨x₀, hx₀⟩ := hne_pt
    have hQ_ne : Q.Nonempty := ⟨dist (T x₀) (S x₀) / dist x₀ o_M, x₀, hx₀, rfl⟩
    have hQ_bdd : BddAbove Q := ⟨dist T S, fun _ ⟨x, hx, hr⟩ ↦ hr ▸ div_dist_le_dist T S hx⟩
    have hsSup_le : sSup Q ≤ dist T S :=
      csSup_le hQ_ne fun _ ⟨x, hx, hr⟩ ↦ hr ▸ div_dist_le_dist T S hx
    have hsSup_nonneg : 0 ≤ sSup Q :=
      (div_nonneg dist_nonneg dist_nonneg).trans (le_csSup hQ_bdd ⟨x₀, hx₀, rfl⟩)
    refine le_antisymm ((dist_le_iff hsSup_nonneg).mpr fun x ↦ ?_) hsSup_le
    by_cases hx : x = o_M
    · rw [hx]; simp
    · exact (div_le_iff₀ (dist_pos.mpr hx)).mp (le_csSup hQ_bdd ⟨x, hx, rfl⟩)
  · push Not at hne_pt
    have hQ_empty : Q = ∅ := by ext r; simp [Q, hne_pt]
    have hdist_zero : dist T S = 0 :=
      le_antisymm ((dist_le_iff le_rfl).mpr fun x ↦ by rw [hne_pt x]; simp) dist_nonneg
    rw [hdist_zero, hQ_empty, Real.sSup_empty]

/-- Indexed supremum formula for $d_e(T, S)$ over `{x : M // x ≠ o_M}`. -/
theorem dist_eq_iSup (T S : ExtBoundedMap M o_M N o_N) :
    dist T S = ⨆ x : {x : M // x ≠ o_M}, dist (T x.1) (S x.1) / dist x.1 o_M := by
  rw [dist_eq_sSup, iSup]; congr 1; ext r
  simp only [mem_ofPred_eq, mem_range, Subtype.exists]
  exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, h.symm⟩, fun ⟨x, hx, h⟩ ↦ ⟨x, hx, h.symm⟩⟩

/-- When the codomain `N` is complete, `ExtBoundedMap M o_M N o_N` is complete under $d_e$. -/
instance instCompleteSpace [CompleteSpace N] : CompleteSpace (ExtBoundedMap M o_M N o_N) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  rw [Metric.cauchySeq_iff] at hu
  have h_pt_cauchy : ∀ x : M, CauchySeq (fun n ↦ u n x) := fun x ↦ by
    refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
    have hR : 0 < dist x o_M + 1 := by positivity
    obtain ⟨K, hK⟩ := hu (ε / (dist x o_M + 1)) (div_pos hε hR)
    refine ⟨K, fun m hm n hn ↦ ?_⟩
    calc dist (u m x) (u n x)
      _ ≤ dist (u m) (u n) * dist x o_M := dist_apply_le (u m) (u n) x
      _ ≤ (ε / (dist x o_M + 1)) * dist x o_M :=
        mul_le_mul_of_nonneg_right (hK m hm n hn).le dist_nonneg
      _ < (ε / (dist x o_M + 1)) * (dist x o_M + 1) :=
        mul_lt_mul_of_pos_left (lt_add_one _) (div_pos hε hR)
      _ = ε := div_mul_cancel₀ ε hR.ne'
  choose lim hlim using fun x ↦ cauchySeq_tendsto_of_complete (h_pt_cauchy x)
  have hdiff_bound : ∀ {ε : ℝ} {K : ℕ},
      (∀ m ≥ K, ∀ n ≥ K, dist (u m) (u n) < ε) →
      ∀ n ≥ K, ∀ x : M, dist (u n x) (lim x) ≤ ε * dist x o_M := by
    intro ε K hK n hn x
    refine le_of_tendsto (tendsto_const_nhds.dist (hlim x))
      (eventually_atTop.mpr ⟨K, fun m hm ↦ ?_⟩)
    exact (dist_apply_le (u n) (u m) x).trans
      (mul_le_mul_of_nonneg_right (hK n hn m hm).le dist_nonneg)
  obtain ⟨K₁, hK₁⟩ := hu 1 zero_lt_one
  obtain ⟨k₁, hk₁_pos, hk₁⟩ := (u K₁).isExtBounded
  have hlim_ext : IsExtBounded o_M o_N lim := ⟨1 + k₁, by linarith, fun x ↦ by
    calc dist (lim x) o_N
      _ ≤ dist (lim x) (u K₁ x) + dist (u K₁ x) o_N := dist_triangle _ _ _
      _ = dist (u K₁ x) (lim x) + dist (u K₁ x) o_N := by rw [dist_comm (lim x)]
      _ ≤ 1 * dist x o_M + k₁ * dist x o_M :=
        add_le_add (hdiff_bound hK₁ K₁ le_rfl x) (hk₁ x)
      _ = (1 + k₁) * dist x o_M := (add_mul _ _ _).symm⟩
  let g : ExtBoundedMap M o_M N o_N := ⟨lim, hlim_ext⟩
  refine ⟨g, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨K, hK⟩ := hu (ε / 2) (half_pos hε)
  exact ⟨K, fun n hn ↦ lt_of_le_of_lt
    ((dist_le_iff (half_pos hε).le).mpr fun x ↦ hdiff_bound hK n hn x) (half_lt_self hε)⟩

end Metric

section NormedGroup

variable {M : Type u} [MetricSpace M] {o_M : M} {Y : Type v} [NormedAddCommGroup Y]

/-- The zero map in `ExtBoundedMap M o_M Y 0`. -/
instance instZero : Zero (ExtBoundedMap M o_M Y (0 : Y)) where
  zero := constBasepoint M o_M Y 0

/-- Pointwise addition on `ExtBoundedMap M o_M Y 0`. -/
instance instAdd : Add (ExtBoundedMap M o_M Y (0 : Y)) where
  add f g := ⟨fun x ↦ f x + g x, by
    obtain ⟨kf, hkf0, hkf⟩ := f.isExtBounded
    obtain ⟨kg, hkg0, hkg⟩ := g.isExtBounded
    refine ⟨kf + kg, add_pos hkf0 hkg0, fun x ↦ ?_⟩
    have hfx : ‖f x‖ ≤ kf * dist x o_M := by simpa only [toFun_eq_coe, dist_zero_right] using hkf x
    have hgx : ‖g x‖ ≤ kg * dist x o_M := by simpa only [toFun_eq_coe, dist_zero_right] using hkg x
    simpa only [dist_zero_right, add_mul] using
      (norm_add_le (f x) (g x)).trans (add_le_add hfx hgx)⟩

/-- Pointwise negation on `ExtBoundedMap M o_M Y 0`. -/
instance instNeg : Neg (ExtBoundedMap M o_M Y (0 : Y)) where
  neg f := ⟨fun x ↦ -f x, by
    obtain ⟨kf, hkf0, hkf⟩ := f.isExtBounded
    exact ⟨kf, hkf0, fun x ↦ by simpa only [toFun_eq_coe, dist_zero_right, norm_neg] using hkf x⟩⟩

/-- Pointwise subtraction on `ExtBoundedMap M o_M Y 0`. -/
instance instSub : Sub (ExtBoundedMap M o_M Y (0 : Y)) where
  sub f g := ⟨fun x ↦ f x - g x, by
    obtain ⟨kf, hkf0, hkf⟩ := f.isExtBounded
    obtain ⟨kg, hkg0, hkg⟩ := g.isExtBounded
    refine ⟨kf + kg, add_pos hkf0 hkg0, fun x ↦ ?_⟩
    have hfx : ‖f x‖ ≤ kf * dist x o_M := by simpa only [toFun_eq_coe, dist_zero_right] using hkf x
    have hgx : ‖g x‖ ≤ kg * dist x o_M := by simpa only [toFun_eq_coe, dist_zero_right] using hkg x
    simpa only [dist_zero_right, add_mul] using
      (norm_sub_le (f x) (g x)).trans (add_le_add hfx hgx)⟩

@[simp] lemma coe_zero : ((0 : ExtBoundedMap M o_M Y (0 : Y)) : M → Y) = 0 := rfl
@[simp] lemma zero_apply (x : M) : (0 : ExtBoundedMap M o_M Y (0 : Y)) x = 0 := rfl
@[simp] lemma coe_add (f g : ExtBoundedMap M o_M Y (0 : Y)) :
    ((f + g : ExtBoundedMap M o_M Y (0 : Y)) : M → Y) = (f : M → Y) + (g : M → Y) := rfl
@[simp] lemma add_apply (f g : ExtBoundedMap M o_M Y (0 : Y)) (x : M) :
    (f + g) x = f x + g x := rfl
@[simp] lemma coe_neg (f : ExtBoundedMap M o_M Y (0 : Y)) :
    ((-f : ExtBoundedMap M o_M Y (0 : Y)) : M → Y) = -(f : M → Y) := rfl
@[simp] lemma neg_apply (f : ExtBoundedMap M o_M Y (0 : Y)) (x : M) : (-f) x = -(f x) := rfl
@[simp] lemma coe_sub (f g : ExtBoundedMap M o_M Y (0 : Y)) :
    ((f - g : ExtBoundedMap M o_M Y (0 : Y)) : M → Y) = (f : M → Y) - (g : M → Y) := rfl
@[simp] lemma sub_apply (f g : ExtBoundedMap M o_M Y (0 : Y)) (x : M) :
    (f - g) x = f x - g x := rfl

/-- Additive commutative group structure on `ExtBoundedMap M o_M Y 0`. -/
instance instAddCommGroup : AddCommGroup (ExtBoundedMap M o_M Y (0 : Y)) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by ext x; exact add_assoc (a x) (b x) (c x)
  zero_add a := by ext x; exact zero_add (a x)
  add_zero a := by ext x; exact add_zero (a x)
  neg_add_cancel a := by ext x; exact neg_add_cancel (a x)
  add_comm a b := by ext x; exact add_comm (a x) (b x)
  sub_eq_add_neg a b := by ext x; exact sub_eq_add_neg (a x) (b x)

/-- The extensively bounded norm $\|f\|_e = d_e(f, 0)$ on `ExtBoundedMap M o_M Y 0`. -/
noncomputable instance instNorm : Norm (ExtBoundedMap M o_M Y (0 : Y)) where
  norm f := dist f 0

/-- Explicit unfolding of the norm on `ExtBoundedMap M o_M Y 0` as `dist f 0`. -/
theorem norm_def (f : ExtBoundedMap M o_M Y (0 : Y)) : ‖f‖ = dist f 0 := rfl

/-- Normed additive commutative group structure on `ExtBoundedMap M o_M Y 0` extending the
existing metric space `instMetricSpace`. -/
noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (ExtBoundedMap M o_M Y (0 : Y)) :=
  { instNorm, instAddCommGroup, instMetricSpace with
    dist_eq f g := by
      rw [norm_def, dist_def, dist_def]; congr 1; ext c
      refine and_congr_right' (forall_congr' fun x ↦ ?_)
      rw [add_apply, neg_apply, zero_apply, dist_zero_right, dist_eq_norm, neg_add_eq_sub,
        norm_sub_rev] }

/-- Supremum formula $\|f\|_e = \sup_{x \neq o_M} \|f(x)\| / d(x, o_M)$ on
`ExtBoundedMap M o_M Y 0`. -/
theorem norm_eq_sSup (f : ExtBoundedMap M o_M Y (0 : Y)) :
    ‖f‖ = sSup { r : ℝ | ∃ x : M, x ≠ o_M ∧ r = ‖f x‖ / dist x o_M } := by
  rw [norm_def, dist_eq_sSup]; simp only [zero_apply, dist_zero_right]

/-- Indexed supremum formula for `‖f‖` over `{x : M // x ≠ o_M}`. -/
theorem norm_eq_iSup (f : ExtBoundedMap M o_M Y (0 : Y)) :
    ‖f‖ = ⨆ x : {x : M // x ≠ o_M}, ‖f x.1‖ / dist x.1 o_M := by
  rw [norm_def, dist_eq_iSup]; simp only [zero_apply, dist_zero_right]

/-- Order characterization of `‖f‖` on `ExtBoundedMap M o_M Y 0`: for `0 ≤ c`, `‖f‖ ≤ c` if and
only if `‖f x‖ ≤ c * dist x o_M` for every `x : M`. -/
theorem norm_le_iff {f : ExtBoundedMap M o_M Y (0 : Y)} {c : ℝ} (hc : 0 ≤ c) :
    ‖f‖ ≤ c ↔ ∀ x : M, ‖f x‖ ≤ c * dist x o_M := by
  rw [norm_def, dist_le_iff hc]; simp only [zero_apply, dist_zero_right]

/-- Pointwise growth bound `‖f x‖ ≤ ‖f‖ * dist x o_M` for `f : ExtBoundedMap M o_M Y 0`. -/
theorem norm_apply_le (f : ExtBoundedMap M o_M Y (0 : Y)) (x : M) :
    ‖f x‖ ≤ ‖f‖ * dist x o_M := by
  have h := dist_apply_le f 0 x
  rwa [zero_apply, dist_zero_right, ← norm_def] at h

/-- Quotient lower bound `‖f x‖ / dist x o_M ≤ ‖f‖` for `x ≠ o_M`. -/
theorem div_dist_le_norm (f : ExtBoundedMap M o_M Y (0 : Y)) {x : M} (hx : x ≠ o_M) :
    ‖f x‖ / dist x o_M ≤ ‖f‖ := by
  have h := div_dist_le_dist f 0 hx
  rwa [zero_apply, dist_zero_right, ← norm_def] at h

/-- Lower-bound witness for `‖f‖`: if `0 < dist x o_M` and `c * dist x o_M ≤ ‖f x‖`, then
`c ≤ ‖f‖`. -/
theorem le_norm_of_mul_dist_le (f : ExtBoundedMap M o_M Y (0 : Y)) {x : M} {c : ℝ}
    (hx : 0 < dist x o_M) (hc : c * dist x o_M ≤ ‖f x‖) : c ≤ ‖f‖ :=
  le_of_mul_le_mul_right (hc.trans (f.norm_apply_le x)) hx

end NormedGroup

section NormedSpaceAndAlgebra

variable {M : Type u} [MetricSpace M] {o_M : M} {N : Type*} [MetricSpace N] {o_N : N}
  {X : Type*} [NormedAddCommGroup X] {Y : Type v} [NormedAddCommGroup Y]
  {Z : Type w} [NormedAddCommGroup Z]

/-- Pointwise scalar multiplication by `ℝ` on `ExtBoundedMap M o_M Y 0`. -/
instance instSMul [NormedSpace ℝ Y] : SMul ℝ (ExtBoundedMap M o_M Y (0 : Y)) where
  smul c f := ⟨fun x ↦ c • f x, by
    obtain ⟨kf, hkf0, hkf⟩ := f.isExtBounded
    refine ⟨|c| * kf + 1, by positivity, fun x ↦ ?_⟩
    have hfx : ‖f x‖ ≤ kf * dist x o_M := by simpa only [toFun_eq_coe, dist_zero_right] using hkf x
    calc dist (c • f x) 0
      _ = |c| * ‖f x‖ := by rw [dist_zero_right, norm_smul, Real.norm_eq_abs]
      _ ≤ |c| * (kf * dist x o_M) := mul_le_mul_of_nonneg_left hfx (abs_nonneg c)
      _ = (|c| * kf) * dist x o_M := (mul_assoc _ _ _).symm
      _ ≤ (|c| * kf + 1) * dist x o_M := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg⟩

@[simp] lemma coe_smul [NormedSpace ℝ Y] (c : ℝ) (f : ExtBoundedMap M o_M Y (0 : Y)) :
    ((c • f : ExtBoundedMap M o_M Y (0 : Y)) : M → Y) = c • (f : M → Y) := rfl
@[simp] lemma smul_apply [NormedSpace ℝ Y] (c : ℝ) (f : ExtBoundedMap M o_M Y (0 : Y)) (x : M) :
    (c • f) x = c • f x := rfl

/-- Real module structure on `ExtBoundedMap M o_M Y 0`. -/
instance instModule [NormedSpace ℝ Y] : Module ℝ (ExtBoundedMap M o_M Y (0 : Y)) where
  one_smul a := by ext x; exact one_smul ℝ (a x)
  mul_smul c d a := by ext x; exact mul_smul c d (a x)
  smul_zero c := by ext x; exact smul_zero c
  smul_add c a b := by ext x; exact smul_add c (a x) (b x)
  add_smul c d a := by ext x; exact add_smul c d (a x)
  zero_smul a := by ext x; exact zero_smul ℝ (a x)

/-- Real normed vector space structure on `ExtBoundedMap M o_M Y 0`. -/
noncomputable instance instNormedSpace [NormedSpace ℝ Y] :
    NormedSpace ℝ (ExtBoundedMap M o_M Y (0 : Y)) where
  norm_smul_le c f := (norm_le_iff (mul_nonneg (norm_nonneg c) (norm_nonneg f))).mpr fun x ↦ by
    simpa only [smul_apply, norm_smul, mul_assoc] using
      mul_le_mul_of_nonneg_left (f.norm_apply_le x) (norm_nonneg c)

/-- On a normed domain `X` with basepoint `0`, `‖f x‖ ≤ ‖f‖ * ‖x‖` for every `x : X`. -/
theorem norm_apply_le_mul_norm (f : ExtBoundedMap X (0 : X) Y (0 : Y)) (x : X) :
    ‖f x‖ ≤ ‖f‖ * ‖x‖ := by simpa only [dist_zero_right] using f.norm_apply_le x

/-- Order characterization of `‖f‖` on a normed domain `X`: for `0 ≤ c`, `‖f‖ ≤ c` if and only if
`‖f x‖ ≤ c * ‖x‖` for all `x : X`. -/
theorem norm_le_iff_mul_norm {f : ExtBoundedMap X (0 : X) Y (0 : Y)} {c : ℝ} (hc : 0 ≤ c) :
    ‖f‖ ≤ c ↔ ∀ x : X, ‖f x‖ ≤ c * ‖x‖ := by
  simpa only [dist_zero_right] using norm_le_iff (f := f) hc

/-- Supremum formula `‖f‖ = sSup { r | ∃ x ≠ 0, r = ‖f x‖ / ‖x‖ }` on a normed domain `X`. -/
theorem norm_eq_sSup_norm (f : ExtBoundedMap X (0 : X) Y (0 : Y)) :
    ‖f‖ = sSup { r : ℝ | ∃ x : X, x ≠ 0 ∧ r = ‖f x‖ / ‖x‖ } := by
  simpa only [dist_zero_right] using norm_eq_sSup f

/-- Submultiplicativity of the extensively bounded norm under composition:
`‖g.comp f‖ ≤ ‖g‖ * ‖f‖`. -/
theorem norm_comp_le (g : ExtBoundedMap Y (0 : Y) Z (0 : Z))
    (f : ExtBoundedMap M o_M Y (0 : Y)) : ‖g.comp f‖ ≤ ‖g‖ * ‖f‖ :=
  (norm_le_iff (mul_nonneg (norm_nonneg g) (norm_nonneg f))).mpr fun x ↦
    (g.norm_apply_le_mul_norm (f x)).trans
      ((mul_le_mul_of_nonneg_left (f.norm_apply_le x) (norm_nonneg g)).trans_eq
        (mul_assoc _ _ _).symm)

@[simp] theorem zero_comp (f : ExtBoundedMap M o_M N o_N) :
    (0 : ExtBoundedMap N o_N Z (0 : Z)).comp f = 0 := rfl
@[simp] theorem comp_zero (g : ExtBoundedMap Y (0 : Y) Z (0 : Z)) :
    g.comp (0 : ExtBoundedMap M o_M Y (0 : Y)) = 0 := by ext x; simp
/-- Right-distributivity `(g₁ + g₂).comp f = g₁.comp f + g₂.comp f`. -/
@[simp] theorem add_comp (g₁ g₂ : ExtBoundedMap N o_N Z (0 : Z)) (f : ExtBoundedMap M o_M N o_N) :
    (g₁ + g₂).comp f = g₁.comp f + g₂.comp f := rfl
@[simp] theorem neg_comp (g : ExtBoundedMap N o_N Z (0 : Z)) (f : ExtBoundedMap M o_M N o_N) :
    (-g).comp f = -(g.comp f) := rfl
@[simp] theorem sub_comp (g₁ g₂ : ExtBoundedMap N o_N Z (0 : Z)) (f : ExtBoundedMap M o_M N o_N) :
    (g₁ - g₂).comp f = g₁.comp f - g₂.comp f := rfl
/-- Compatibility `(c • g).comp f = c • (g.comp f)`. -/
@[simp] theorem smul_comp [NormedSpace ℝ Z] (c : ℝ) (g : ExtBoundedMap N o_N Z (0 : Z))
    (f : ExtBoundedMap M o_M N o_N) : (c • g).comp f = c • (g.comp f) := rfl

/-- On any normed group `X`, the identity map `ExtBoundedMap.id X 0` has norm at most `1`. -/
theorem norm_id_le : ‖ExtBoundedMap.id X (0 : X)‖ ≤ 1 :=
  (norm_le_iff_mul_norm zero_le_one).mpr fun _ ↦ by simp

/-- On any nontrivial normed group `X`, `‖ExtBoundedMap.id X 0‖ = 1`. -/
@[simp] theorem norm_id [Nontrivial X] : ‖ExtBoundedMap.id X (0 : X)‖ = 1 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  exact le_antisymm norm_id_le (le_norm_of_mul_dist_le (ExtBoundedMap.id X (0 : X))
    (dist_pos.mpr hx) (by simp [dist_zero_right]))

end NormedSpaceAndAlgebra

end ExtBoundedMap

end Papers.arxiv_2410_10677
