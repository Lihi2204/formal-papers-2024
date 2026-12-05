module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongxuan Yang, Xiaojun Huang, "A note on
   weak mean equicontinuity and strong mean sensitivity", arXiv:2401.09741v1,
   https://arxiv.org/abs/2401.09741. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_09741.StrongMeanSensitivity
public import Papers.arxiv_2401_09741.MeanTuples
public import Papers.arxiv_2401_09741.FunctionEquicontinuity
public import PaperLib.Dynamics.Minimal.Equicontinuous.Witnesses
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Appendix Equivalences and Intended-Domain Benchmarks

Formalization of Section 9 (Appendix, `main.tex:1603–1659`) and
two intended-domain non-vacuity benchmarks for Zhongxuan Yang and Xiaojun Huang, *"A note on weak
mean equicontinuity and strong mean sensitivity"*, `arXiv:2401.09741v1`:

1. Appendix Claim (`main.tex:1621`) and Theorems 1–3 (`main.tex:1615–1648`): Baire-category
   equivalences between mean sensitivity, strong mean sensitivity, $f$-strong mean sensitivity, and
   their in-the-mean counterparts on compact metric spaces.
2. Appendix Theorems 5–7 (`main.tex:1654–1658`): equivalences of the "almost" equicontinuity
   notions for point-transitive (`Dynamics.IsPointTransitive`) compact metric systems, and
   unconditionally for Theorem 6 without any transitivity assumption.
3. Appendix Theorem 4 (`main.tex:1650`): equality
   $SM_{\overline{F}}(X, T) = MS_{\overline{F}}(X, T)$ and shared nonemptiness for every continuous
   point-transitive (`Dynamics.IsPointTransitive`) compact metric system (proved via nested open
   balls, hit-count shift estimates, and compactness in the topologically transitive case, and via
   empty tuple sets when an isolated transitive point exists, without relying on the flawed general
   converses of Section 6).
4. Intended-domain benchmarks: irrational circle rotations on `UnitAddCircle` (minimal, weakly mean
   equicontinuous, weakly equicontinuous in the mean, weakly density-equicontinuous, $f$-weakly mean
   equicontinuous for all $f$, empty tuple sets) and the full one-sided $2$-shift on `ℕ → Bool`
   (topologically transitive, strong mean sensitive, strong sensitive in the mean, weakly
   $\overline{F}$-sensitive in the mean, density $\overline{F}$-sensitive, nonempty tuple sets).
-/

public section

namespace Papers.arxiv_2401_09741

open Filter Topology

/-! ### Private Helpers -/

section Helpers

private lemma continuous_finset_sum_real {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_meanOrbitalStep {X : Type*} [PseudoMetricSpace X] {T : X → X}
    (hT : Continuous T) (n : ℕ) :
    Continuous (fun p : X × X ↦ meanOrbitalStep T n p.1 p.2) := by
  simp_rw [meanOrbitalStep_def]
  exact (continuous_finset_sum_real _ fun k _ ↦
    ((hT.iterate (k + 1)).comp continuous_fst).dist
      ((hT.iterate (k + 1)).comp continuous_snd)).div_const _

private lemma meanOrbitalStep_nonneg {X : Type*} [PseudoMetricSpace X] (T : X → X) (n : ℕ)
    (x y : X) : 0 ≤ meanOrbitalStep T n x y := by
  rw [meanOrbitalStep_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ dist_nonneg) (Nat.cast_nonneg n)

private lemma meanOrbitalStep_comm {X : Type*} [PseudoMetricSpace X] (T : X → X) (n : ℕ)
    (x y : X) : meanOrbitalStep T n x y = meanOrbitalStep T n y x := by
  simp only [meanOrbitalStep_def, dist_comm]

private lemma meanOrbitalStep_triangle {X : Type*} [PseudoMetricSpace X] (T : X → X) (n : ℕ)
    (x y z : X) : meanOrbitalStep T n x z ≤ meanOrbitalStep T n x y + meanOrbitalStep T n y z := by
  rw [meanOrbitalStep_def, meanOrbitalStep_def, meanOrbitalStep_def, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ ↦ dist_triangle _ _ _

private lemma meanOrbitalStep_le_diam {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    (T : X → X) (n : ℕ) (x y : X) :
    meanOrbitalStep T n x y ≤ Metric.diam (Set.univ : Set X) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa [meanOrbitalStep_def] using Metric.diam_nonneg
  · rw [meanOrbitalStep_def, div_le_iff₀ (Nat.cast_pos.mpr hn)]
    exact (Finset.sum_le_sum fun _ _ ↦ Metric.dist_le_diam_of_mem isCompact_univ.isBounded
      (Set.mem_univ _) (Set.mem_univ _)).trans_eq (by simp [mul_comm])

private lemma isBoundedUnder_meanOrbitalStep {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    (T : X → X) (x y : X) : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ meanOrbitalStep T n x y) :=
  isBoundedUnder_of ⟨Metric.diam (Set.univ : Set X), fun n ↦ meanOrbitalStep_le_diam T n x y⟩

private lemma isCoboundedUnder_le_meanOrbitalStep {X : Type*} [PseudoMetricSpace X] (T : X → X)
    (x y : X) : IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ meanOrbitalStep T n x y) :=
  isCoboundedUnder_le_of_eventually_le atTop
    (Eventually.of_forall fun n ↦ meanOrbitalStep_nonneg T n x y)

private lemma isBoundedUnder_ge_meanOrbitalStep {X : Type*} [PseudoMetricSpace X] (T : X → X)
    (x y : X) : IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ meanOrbitalStep T n x y) :=
  isBoundedUnder_of ⟨0, fun n ↦ meanOrbitalStep_nonneg T n x y⟩

private lemma isClosed_weakMeanStep_le_rel {X : Type*} [PseudoMetricSpace X] {T : X → X}
    (hT : Continuous T) (n : ℕ) (c : ℝ) :
    IsClosed {p : X × X | weakMeanStep T n p.1 p.2 ≤ c} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa [weakMeanStep_zero] using isClosed_le (continuous_const (y := (0 : ℝ))) continuous_const
  · have heq : {p : X × X | weakMeanStep T n p.1 p.2 ≤ c} =
        ⋃ σ : Equiv.Perm (Fin n), {p : X × X |
          (∑ i : Fin n, dist (T^[i.1 + 1] p.1) (T^[(σ i).1 + 1] p.2)) / (n : ℝ) ≤ c} := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, weakMeanStep_def, permDistSum_def]
      refine ⟨fun hp ↦ ?_, fun ⟨σ, hσ⟩ ↦ (div_le_div_of_nonneg_right
        (Finset.inf'_le _ (Finset.mem_univ σ)) (Nat.cast_nonneg n)).trans hσ⟩
      obtain ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun σ : Equiv.Perm (Fin n) ↦ ∑ i : Fin n, dist (T^[i.1 + 1] p.1) (T^[(σ i).1 + 1] p.2))
      exact ⟨σ, hσ ▸ hp⟩
    rw [heq]
    exact isClosed_iUnion_of_finite fun σ ↦ isClosed_le
      ((continuous_finset_sum_real Finset.univ fun i _ ↦
        ((hT.iterate (i.1 + 1)).comp continuous_fst).dist
          ((hT.iterate ((σ i).1 + 1)).comp continuous_snd)).div_const _) continuous_const

private lemma isClosed_funcWeakMeanStep_le_rel {X : Type*} [TopologicalSpace X] {T : X → X}
    (hT : Continuous T) (f : C(X, ℝ)) (n : ℕ) (c : ℝ) :
    IsClosed {p : X × X | funcWeakMeanStep T f n p.1 p.2 ≤ c} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa [funcWeakMeanStep_zero] using
      isClosed_le (continuous_const (y := (0 : ℝ))) continuous_const
  · have heq : {p : X × X | funcWeakMeanStep T f n p.1 p.2 ≤ c} =
        ⋃ σ : Equiv.Perm (Fin n), {p : X × X |
          (∑ i : Fin n, |f (T^[i.1 + 1] p.1) - f (T^[(σ i).1 + 1] p.2)|) / (n : ℝ) ≤ c} := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, funcWeakMeanStep_def, permDistSum_def]
      refine ⟨fun hp ↦ ?_, fun ⟨σ, hσ⟩ ↦ (div_le_div_of_nonneg_right
        (Finset.inf'_le _ (Finset.mem_univ σ)) (Nat.cast_nonneg n)).trans hσ⟩
      obtain ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun σ : Equiv.Perm (Fin n) ↦
          ∑ i : Fin n, |f (T^[i.1 + 1] p.1) - f (T^[(σ i).1 + 1] p.2)|)
      exact ⟨σ, hσ ▸ hp⟩
    rw [heq]
    exact isClosed_iUnion_of_finite fun σ ↦ isClosed_le
      ((continuous_finset_sum_real Finset.univ fun i _ ↦
        ((f.continuous.comp (hT.iterate (i.1 + 1))).comp continuous_fst).sub
          ((f.continuous.comp (hT.iterate ((σ i).1 + 1))).comp continuous_snd) |>.abs).div_const _)
      continuous_const

private lemma dense_compl_iInter_of_isClosed_interior_eq_empty {Y : Type*} [TopologicalSpace Y]
    [BaireSpace Y] {F : ℕ → Set Y} (hclosed : ∀ m : ℕ, IsClosed (F m))
    (hint : ∀ m : ℕ, interior (F m) = ∅) : Dense (⋂ m : ℕ, (F m)ᶜ) := by
  refine dense_of_mem_residual (countable_iInter_mem.mpr fun m ↦
    residual_of_dense_open (isOpen_compl_iff.mpr (hclosed m)) ?_)
  rw [dense_iff_closure_eq, closure_compl, hint m, Set.compl_empty]

private lemma isBoundedUnder_div_nat (f : ℕ → ℕ) (hf : ∀ n, f n ≤ n) :
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ (f n : ℝ) / (n : ℝ)) :=
  isBoundedUnder_of ⟨1, fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact (div_le_one (Nat.cast_pos.mpr hn)).mpr (Nat.cast_le.mpr (hf n))⟩

end Helpers

/-! ### Appendix Claim and Theorems 1–3 (`main.tex:1615–1648`) -/

section AppendixThms1To3

/-- Appendix Claim (`main.tex:1621`): under sensitivity in the mean with constant $\delta > 0$,
each closed tail set $F_m = \{(x, y) : \forall n > m, \frac{1}{n} \sum_{k=1}^n d(T^k x, T^k y)
\le \delta / 3\}$ has empty interior in $X \times X$. -/
theorem interior_meanBoundedTailSet_eq_empty_of_isSensitiveInMean {X : Type*} [PseudoMetricSpace X]
    {T : X → X} (hT : Continuous T) {δ : ℝ} (hδ : 0 < δ)
    (hsens : ∀ U : Set X, IsOpen U → U.Nonempty →
      ∃ n : ℕ, 1 ≤ n ∧ ∃ x ∈ U, ∃ y ∈ U, δ < meanOrbitalStep T n x y)
    (m : ℕ) : interior (meanBoundedTailSet T δ m) = ∅ := by
  by_contra hne
  obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.mpr hne
  obtain ⟨U, V, hU, hV, hpU, hpV, hUV_sub⟩ := (isOpen_prod_iff.mp isOpen_interior) p.1 p.2 hp
  have hsub : U ×ˢ V ⊆ meanBoundedTailSet T δ m := hUV_sub.trans interior_subset
  let y₀ : X := p.2
  have hy₀V : y₀ ∈ V := hpV
  have htail : ∀ x₁ ∈ U, ∀ x₂ ∈ U, ∀ n : ℕ, m < n → meanOrbitalStep T n x₁ x₂ ≤ 2 * δ / 3 := by
    intro x₁ hx₁ x₂ hx₂ n hn
    have h1 := mem_meanBoundedTailSet_iff.mp (hsub (show (x₁, y₀) ∈ U ×ˢ V from ⟨hx₁, hy₀V⟩)) n hn
    have h2 := mem_meanBoundedTailSet_iff.mp (hsub (show (x₂, y₀) ∈ U ×ˢ V from ⟨hx₂, hy₀V⟩)) n hn
    rw [meanOrbitalStep_comm] at h2
    linarith [meanOrbitalStep_triangle T n x₁ y₀ x₂]
  let u₀ : X := p.1
  let U' : Set X := U ∩ ⋂ k ∈ Finset.Icc 1 m, {x : X | dist (T^[k] x) (T^[k] u₀) < δ / 3}
  have hU'_open : IsOpen U' := hU.inter (isOpen_biInter_finset fun k _ ↦
    isOpen_lt ((hT.iterate k).dist continuous_const) continuous_const)
  have hu₀U' : u₀ ∈ U' := ⟨hpU, Set.mem_iInter₂.mpr fun k _ ↦ by
    rw [Set.mem_ofPred_eq, dist_self]; positivity⟩
  obtain ⟨n, hn1, x₁, hx₁, x₂, hx₂, hgt⟩ := hsens U' hU'_open ⟨u₀, hu₀U'⟩
  rcases le_or_gt n m with hnm | hmn
  · have hstep_lt : meanOrbitalStep T n x₁ x₂ < 2 * δ / 3 := by
      rw [meanOrbitalStep_def, div_lt_iff₀ (Nat.cast_pos.mpr hn1)]
      have hterm : ∀ k ∈ Finset.range n, dist (T^[k + 1] x₁) (T^[k + 1] x₂) < 2 * δ / 3 := by
        intro k hk
        have hk_icc : k + 1 ∈ Finset.Icc 1 m :=
          Finset.mem_Icc.mpr ⟨Nat.succ_pos k, (Finset.mem_range.mp hk).trans_le hnm⟩
        have h1 : dist (T^[k + 1] x₁) (T^[k + 1] u₀) < δ / 3 := Set.mem_iInter₂.mp hx₁.2 _ hk_icc
        have h2 : dist (T^[k + 1] x₂) (T^[k + 1] u₀) < δ / 3 := Set.mem_iInter₂.mp hx₂.2 _ hk_icc
        rw [dist_comm] at h2
        linarith [dist_triangle (T^[k + 1] x₁) (T^[k + 1] u₀) (T^[k + 1] x₂)]
      calc ∑ k ∈ Finset.range n, dist (T^[k + 1] x₁) (T^[k + 1] x₂)
          < ∑ _ ∈ Finset.range n, (2 * δ / 3) :=
            Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hn1⟩ hterm
        _ = (2 * δ / 3) * (n : ℝ) := by simp [mul_comm]
    linarith
  · linarith [htail x₁ hx₁.1 x₂ hx₂.1 n hmn]

/-- Appendix Theorem 1 (`main.tex:1615`): on a compact metric space, a continuous map $T$ is mean
sensitive if and only if it is sensitive in the mean. -/
theorem isMeanSensitive_iff_isSensitiveInMean {X : Type*} [MetricSpace X] [CompactSpace X]
    {T : X → X} (hT : Continuous T) : IsMeanSensitive T ↔ IsSensitiveInMean T := by
  constructor
  · intro hmean; obtain ⟨δ, hδ, hU⟩ := isMeanSensitive_iff.mp hmean
    refine isSensitiveInMean_iff.mpr ⟨δ, hδ, fun U hUo hUne ↦ ?_⟩
    obtain ⟨x, hx, y, hy, hlim⟩ := hU U hUo hUne
    obtain ⟨n, hn1, hnδ⟩ := (frequently_atTop.mp (frequently_lt_of_lt_limsup
      (isCoboundedUnder_le_meanOrbitalStep T x y) hlim)) 1
    exact ⟨n, hn1, x, hx, y, hy, hnδ⟩
  · intro hsim; obtain ⟨δ, hδ, hU⟩ := isSensitiveInMean_iff.mp hsim
    have hF_closed : ∀ m : ℕ, IsClosed (meanBoundedTailSet T δ m) := fun m ↦ by
      have heq : meanBoundedTailSet T δ m =
          ⋂ (n : ℕ), ⋂ (_ : m < n), {p : X × X | meanOrbitalStep T n p.1 p.2 ≤ δ / 3} := by
        ext p; simp only [mem_meanBoundedTailSet_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      rw [heq]
      exact isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦
        isClosed_le (continuous_meanOrbitalStep hT n) continuous_const
    have hdense := dense_compl_iInter_of_isClosed_interior_eq_empty hF_closed
      (interior_meanBoundedTailSet_eq_empty_of_isSensitiveInMean hT hδ hU)
    refine isMeanSensitive_iff.mpr ⟨δ / 4, by positivity, fun U hUo hUne ↦ ?_⟩
    obtain ⟨⟨x, y⟩, ⟨hxU, hyU⟩, hmem⟩ :=
      hdense.inter_open_nonempty (U ×ˢ U) (hUo.prod hUo) (hUne.prod hUne)
    have hfreq : ∃ᶠ n in atTop, δ / 3 ≤ meanOrbitalStep T n x y := frequently_atTop.mpr fun m ↦ by
      have hnot : (x, y) ∉ meanBoundedTailSet T δ m := Set.mem_iInter.mp hmem m
      rw [mem_meanBoundedTailSet_iff] at hnot; push Not at hnot
      obtain ⟨n, hmn, hgt⟩ := hnot; exact ⟨n, hmn.le, hgt.le⟩
    exact ⟨x, hxU, y, hyU, (by linarith : δ / 4 < δ / 3).trans_le
      (le_limsup_of_frequently_le hfreq (isBoundedUnder_meanOrbitalStep T x y))⟩

/-- Appendix Theorem 2 (`main.tex:1645`): on a compact metric space, a continuous map $T$ is
strong mean sensitive if and only if it is strong sensitive in the mean. -/
theorem isStrongMeanSensitive_iff_isStrongSensitiveInMean {X : Type*} [MetricSpace X]
    [CompactSpace X] {T : X → X} (hT : Continuous T) :
    IsStrongMeanSensitive T ↔ IsStrongSensitiveInMean T := by
  refine ⟨IsStrongMeanSensitive.isStrongSensitiveInMean, fun hsim ↦ ?_⟩
  obtain ⟨δ, hδ, hU⟩ := (isStrongSensitiveInMean_iff_forall_open_exists_ge hT).mp hsim
  let F : ℕ → Set (X × X) :=
    fun m ↦ {p : X × X | ∀ n : ℕ, m < n → weakMeanStep T n p.1 p.2 ≤ δ / 3}
  have hF_closed : ∀ m : ℕ, IsClosed (F m) := fun m ↦ by
    have heq : F m = ⋂ (n : ℕ), ⋂ (_ : m < n), {p : X × X | weakMeanStep T n p.1 p.2 ≤ δ / 3} := by
      ext p; simp only [F, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [heq]
    exact isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦ isClosed_weakMeanStep_le_rel hT n _
  have hF_int : ∀ m : ℕ, interior (F m) = ∅ := fun m ↦ by
    by_contra hne
    obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.mpr hne
    obtain ⟨U, V, hUo, hVo, hpU, hpV, hUV_sub⟩ := (isOpen_prod_iff.mp isOpen_interior) p.1 p.2 hp
    have hsub : U ×ˢ V ⊆ F m := hUV_sub.trans interior_subset
    obtain ⟨n, hn_ge, _, x₁, hx₁, x₂, hx₂, hgt⟩ := hU U hUo ⟨p.1, hpU⟩ (m + 1)
    have h1 : weakMeanStep T n x₁ p.2 ≤ δ / 3 :=
      hsub (show (x₁, p.2) ∈ U ×ˢ V from ⟨hx₁, hpV⟩) n hn_ge
    have h2 : weakMeanStep T n p.2 x₂ ≤ δ / 3 := by
      rw [weakMeanStep_comm]; exact hsub (show (x₂, p.2) ∈ U ×ˢ V from ⟨hx₂, hpV⟩) n hn_ge
    linarith [weakMeanStep_triangle T n x₁ p.2 x₂]
  have hdense := dense_compl_iInter_of_isClosed_interior_eq_empty hF_closed hF_int
  refine isStrongMeanSensitive_iff_forall_open.mpr ⟨δ / 4, by positivity, fun U hUo hUne ↦ ?_⟩
  obtain ⟨⟨x, y⟩, ⟨hxU, hyU⟩, hmem⟩ :=
    hdense.inter_open_nonempty (U ×ˢ U) (hUo.prod hUo) (hUne.prod hUne)
  have hfreq : ∃ᶠ n in atTop, δ / 3 ≤ weakMeanStep T n x y := frequently_atTop.mpr fun m ↦ by
    have hnot : ¬ ∀ n : ℕ, m < n → weakMeanStep T n x y ≤ δ / 3 := fun hle ↦
      Set.mem_iInter.mp hmem m hle
    push Not at hnot
    obtain ⟨n, hmn, hgt⟩ := hnot; exact ⟨n, hmn.le, hgt.le⟩
  exact ⟨x, hxU, y, hyU, (by linarith : δ / 4 < δ / 3).trans_le
    (upperWeakMeanDist_def T x y ▸ le_limsup_of_frequently_le hfreq
      (isBoundedUnder_weakMeanStep T x y))⟩

/-- Appendix Theorem 3 (`main.tex:1647`): on a compact metric space, a continuous map $T$ is
$f$-strong mean sensitive if and only if it is $f$-strong sensitive in the mean for every
$f \in C(X, \mathbb{R})$. -/
theorem isFuncStrongMeanSensitive_iff_isFuncStrongSensitiveInMean {X : Type*} [MetricSpace X]
    [CompactSpace X] {T : X → X} (hT : Continuous T) (f : C(X, ℝ)) :
    IsFuncStrongMeanSensitive T f ↔ IsFuncStrongSensitiveInMean T f := by
  constructor
  · intro h; obtain ⟨δ, hδ, hU⟩ := isFuncStrongMeanSensitive_iff.mp h
    refine isFuncStrongSensitiveInMean_iff.mpr ⟨δ, hδ, fun U hUo hUne ↦ ?_⟩
    obtain ⟨x, hx, y, hy, hlim⟩ := hU U hUo hUne
    rw [upperFuncWeakMeanDist_def] at hlim
    obtain ⟨n, hn1, hnδ⟩ := (frequently_atTop.mp (frequently_lt_of_lt_limsup
      (isCoboundedUnder_le_funcWeakMeanStep T f x y) hlim)) 1
    exact ⟨n, hn1, x, hx, y, hy, hnδ⟩
  · intro h; obtain ⟨δ, hδ, hU⟩ := isFuncStrongSensitiveInMean_iff.mp h
    have hU_ge : ∀ U : Set X, IsOpen U → U.Nonempty → ∀ N : ℕ,
        ∃ n : ℕ, N < n ∧ ∃ x ∈ U, ∃ y ∈ U, δ < funcWeakMeanStep T f n x y := by
      intro U hUo ⟨u₀, hu₀⟩ N
      let V : Set X := U ∩ ⋂ k ∈ Finset.Icc 1 N, {x : X | |f (T^[k] x) - f (T^[k] u₀)| < δ / 2}
      have hVo : IsOpen V := hUo.inter (isOpen_biInter_finset fun k _ ↦
        isOpen_lt ((f.continuous.comp (hT.iterate k)).sub continuous_const).abs continuous_const)
      have hu₀V : u₀ ∈ V := ⟨hu₀, Set.mem_iInter₂.mpr fun k _ ↦ by
        rw [Set.mem_ofPred_eq, sub_self, abs_zero]; positivity⟩
      obtain ⟨n, hn1, x, hxV, y, hyV, hgt⟩ := hU V hVo ⟨u₀, hu₀V⟩
      refine ⟨n, ?_, x, hxV.1, y, hyV.1, hgt⟩
      by_contra hle; have hnN : n ≤ N := Nat.le_of_not_lt hle
      have hstep_lt : funcWeakMeanStep T f n x y < δ := by
        rw [funcWeakMeanStep_def, permDistSum_def, div_lt_iff₀ (Nat.cast_pos.mpr hn1)]
        refine (Finset.inf'_le _ (Finset.mem_univ (Equiv.refl (Fin n)))).trans_lt ?_
        have hterm : ∀ i : Fin n, |f (T^[i.1 + 1] x) - f (T^[i.1 + 1] y)| < δ := fun i ↦ by
          have hi : i.1 + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hx1 := Set.mem_iInter₂.mp hxV.2 _ hi
          have hy1 := Set.mem_iInter₂.mp hyV.2 _ hi
          rw [Set.mem_ofPred_eq] at hx1 hy1
          exact (abs_sub_le _ (f (T^[i.1 + 1] u₀)) _).trans_lt
            (by rw [abs_sub_comm (f (T^[i.1 + 1] u₀))]; linarith)
        calc ∑ i : Fin n, |f (T^[i.1 + 1] x) - f (T^[i.1 + 1] y)|
            < ∑ _ : Fin n, δ :=
              Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn1⟩, Finset.mem_univ _⟩ fun i _ ↦ hterm i
          _ = δ * (n : ℝ) := by simp [mul_comm]
      exact (hgt.trans hstep_lt).false
    let F : ℕ → Set (X × X) :=
      fun m ↦ {p : X × X | ∀ n : ℕ, m < n → funcWeakMeanStep T f n p.1 p.2 ≤ δ / 3}
    have hF_closed : ∀ m : ℕ, IsClosed (F m) := fun m ↦ by
      have heq : F m = ⋂ (n : ℕ), ⋂ (_ : m < n),
          {p : X × X | funcWeakMeanStep T f n p.1 p.2 ≤ δ / 3} := by
        ext p; simp only [F, Set.mem_iInter, Set.mem_ofPred_eq]
      rw [heq]
      exact isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦
        isClosed_funcWeakMeanStep_le_rel hT f n _
    have hF_int : ∀ m : ℕ, interior (F m) = ∅ := fun m ↦ by
      by_contra hne
      obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.mpr hne
      obtain ⟨U, V, hUo, hVo, hpU, hpV, hUV_sub⟩ :=
        (isOpen_prod_iff.mp isOpen_interior) p.1 p.2 hp
      have hsub : U ×ˢ V ⊆ F m := hUV_sub.trans interior_subset
      obtain ⟨n, hmn, x₁, hx₁, x₂, hx₂, hgt⟩ := hU_ge U hUo ⟨p.1, hpU⟩ m
      have h1 : funcWeakMeanStep T f n x₁ p.2 ≤ δ / 3 :=
        hsub (show (x₁, p.2) ∈ U ×ˢ V from ⟨hx₁, hpV⟩) n hmn
      have h2 : funcWeakMeanStep T f n p.2 x₂ ≤ δ / 3 := by
        rw [funcWeakMeanStep_comm]
        exact hsub (show (x₂, p.2) ∈ U ×ˢ V from ⟨hx₂, hpV⟩) n hmn
      linarith [funcWeakMeanStep_triangle T f n x₁ p.2 x₂]
    have hdense := dense_compl_iInter_of_isClosed_interior_eq_empty hF_closed hF_int
    refine isFuncStrongMeanSensitive_iff.mpr ⟨δ / 4, by positivity, fun U hUo hUne ↦ ?_⟩
    obtain ⟨⟨x, y⟩, ⟨hxU, hyU⟩, hmem⟩ :=
      hdense.inter_open_nonempty (U ×ˢ U) (hUo.prod hUo) (hUne.prod hUne)
    have hfreq : ∃ᶠ n in atTop, δ / 3 ≤ funcWeakMeanStep T f n x y :=
      frequently_atTop.mpr fun m ↦ by
      have hnot : ¬ ∀ n : ℕ, m < n → funcWeakMeanStep T f n x y ≤ δ / 3 := fun hle ↦
        Set.mem_iInter.mp hmem m hle
      push Not at hnot
      obtain ⟨n, hmn, hgt⟩ := hnot; exact ⟨n, hmn.le, hgt.le⟩
    exact ⟨x, hxU, y, hyU, (by linarith : δ / 4 < δ / 3).trans_le
      (upperFuncWeakMeanDist_def T f x y ▸ le_limsup_of_frequently_le hfreq
        (isBoundedUnder_funcWeakMeanStep T f x y))⟩

end AppendixThms1To3

/-! ### Appendix Theorems 5–7 (`main.tex:1654–1658`) -/

section AppendixThms5To7

/-- Appendix Theorem 6 (`main.tex:1656`, unconditional): on a compact metric space, a continuous
map $T$ and $f \in C(X, \mathbb{R})$ satisfy $f$-almost weak mean equicontinuity if and only if
they satisfy $f$-almost weak equicontinuity in the mean, without any transitivity or nonemptiness
assumption. -/
theorem isFuncAlmostWeaklyMeanEquicontinuous_iff_isFuncAlmostWeaklyEquicontinuousInMean
    {X : Type*} [MetricSpace X] [CompactSpace X] {T : X → X} (hT : Continuous T)
    (f : C(X, ℝ)) :
    IsFuncAlmostWeaklyMeanEquicontinuous T f ↔ IsFuncAlmostWeaklyEquicontinuousInMean T f := by
  constructor
  · intro hres
    rw [isFuncAlmostWeaklyMeanEquicontinuous_iff] at hres
    rw [isFuncAlmostWeaklyEquicontinuousInMean_iff, funcWeakEquicontinuousInMeanSet_eq_iInter,
      countable_iInter_mem]
    intro m
    refine residual_of_dense_open (isOpen_funcInMeanEpsSet T f _) ?_
    rw [dense_iff_inter_open]
    intro U hUo hUne
    let ε : ℝ := 1 / (m + 1 : ℝ)
    have hε : 0 < ε := by positivity
    obtain ⟨x₀, hx₀U, hx₀mem⟩ := (dense_of_mem_residual hres).inter_open_nonempty U hUo hUne
    obtain ⟨δ₀, hδ₀, hb₀⟩ :=
      isFuncWeaklyMeanEquicontinuousPt_iff.mp (mem_funcWeakMeanEquicontinuousSet_iff.mp hx₀mem)
        (ε / 4) (by positivity)
    obtain ⟨δU, hδU, hbU⟩ := Metric.isOpen_iff.mp hUo x₀ hx₀U
    let δ₁ : ℝ := min (δ₀ / 2) (δU / 2)
    have hδ₁ : 0 < δ₁ := lt_min (half_pos hδ₀) (half_pos hδU)
    let K : Set X := Metric.closedBall x₀ δ₁
    have hK_ball : K ⊆ Metric.ball x₀ δ₀ :=
      Metric.closedBall_subset_ball (by linarith [min_le_left (δ₀ / 2) (δU / 2)])
    have hK_U : K ⊆ U :=
      (Metric.closedBall_subset_ball (by linarith [min_le_right (δ₀ / 2) (δU / 2)])).trans hbU
    let A : ℕ → Set X := fun k ↦
      K ∩ ⋂ (n : ℕ) (_ : k ≤ n), {y : X | funcWeakMeanStep T f n y x₀ ≤ ε / 3}
    have hA_closed : ∀ k : ℕ, IsClosed (A k) := fun k ↦ Metric.isClosed_closedBall.inter <|
      isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦
        (isClosed_funcWeakMeanStep_le_rel hT f n (ε / 3)).preimage
          (continuous_id.prodMk continuous_const)
    have hK_cov : K ⊆ ⋃ k : ℕ, A k := fun y hy ↦ by
      have hy_up : upperFuncWeakMeanDist T f y x₀ < ε / 3 := by
        rw [upperFuncWeakMeanDist_comm]
        exact (hb₀ y (hK_ball hy)).trans (by linarith)
      obtain ⟨k, hk⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt
        (upperFuncWeakMeanDist_def T f y x₀ ▸ hy_up) (isBoundedUnder_funcWeakMeanStep T f y x₀))
      exact Set.mem_iUnion.mpr ⟨k, hy, Set.mem_iInter₂.mpr fun n hn ↦ (hk n hn).le⟩
    obtain ⟨m₁, z, hz_int⟩ : ∃ m₁ : ℕ, (interior (A m₁)).Nonempty := by
      by_contra hno; push Not at hno
      have hsub := interior_mono (Metric.ball_subset_closedBall.trans hK_cov)
      rw [Metric.isOpen_ball.interior_eq, interior_iUnion_of_isClosed hA_closed
        fun k ↦ (hA_closed k).isNowhereDense_iff.mpr (hno k)] at hsub
      exact absurd (hsub (Metric.mem_ball_self hδ₁)) (Set.notMem_empty _)
    have hz_mem : z ∈ A m₁ := interior_subset hz_int
    have hzU : z ∈ U := hK_U hz_mem.1
    obtain ⟨δV, hδV, hbV⟩ := Metric.isOpen_iff.mp isOpen_interior z hz_int
    choose η_fn hη_pos hη_dist using fun i : ℕ ↦ Metric.continuousAt_iff.mp
      ((f.continuous.comp (hT.iterate i)).continuousAt (x := z)) (ε / 3) (by positivity)
    have hne_fin : (Finset.range (m₁ + 1)).Nonempty :=
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos m₁)⟩
    let δ : ℝ := min δV ((Finset.range (m₁ + 1)).inf' hne_fin η_fn)
    have hδ : 0 < δ := lt_min hδV ((Finset.lt_inf'_iff hne_fin).mpr fun i _ ↦ hη_pos i)
    refine ⟨z, hzU, mem_funcInMeanEpsSet_iff.mpr ⟨δ, hδ, fun y₁ hy₁ y₂ hy₂ n hn ↦ ?_⟩⟩
    rcases le_or_gt m₁ n with hmn | hnm
    · have h1 := Set.mem_ofPred_eq.mp (Set.mem_iInter₂.mp
        (interior_subset (hbV (Metric.ball_subset_ball (min_le_left _ _) hy₁))).2 n hmn)
      have h2 := Set.mem_ofPred_eq.mp (Set.mem_iInter₂.mp
        (interior_subset (hbV (Metric.ball_subset_ball (min_le_left _ _) hy₂))).2 n hmn)
      rw [funcWeakMeanStep_comm] at h2
      linarith [funcWeakMeanStep_triangle T f n y₁ x₀ y₂]
    · rw [funcWeakMeanStep_def, permDistSum_def, div_lt_iff₀ (Nat.cast_pos.mpr hn)]
      refine (Finset.inf'_le _ (Finset.mem_univ (Equiv.refl (Fin n)))).trans_lt ?_
      have hterm : ∀ i : Fin n, |f (T^[i.1 + 1] y₁) - f (T^[i.1 + 1] y₂)| < ε := fun i ↦ by
        have hi_mem : i.1 + 1 ∈ Finset.range (m₁ + 1) := Finset.mem_range.mpr (by omega)
        have h1 : |f (T^[i.1 + 1] y₁) - f (T^[i.1 + 1] z)| < ε / 3 := by
          simpa only [Function.comp_apply, Real.dist_eq] using hη_dist (i.1 + 1)
            ((Metric.mem_ball.mp hy₁).trans_le ((min_le_right _ _).trans
              (Finset.inf'_le _ hi_mem)))
        have h2 : |f (T^[i.1 + 1] y₂) - f (T^[i.1 + 1] z)| < ε / 3 := by
          simpa only [Function.comp_apply, Real.dist_eq] using hη_dist (i.1 + 1)
            ((Metric.mem_ball.mp hy₂).trans_le ((min_le_right _ _).trans
              (Finset.inf'_le _ hi_mem)))
        exact (abs_sub_le _ (f (T^[i.1 + 1] z)) _).trans_lt
          (by rw [abs_sub_comm (f (T^[i.1 + 1] z))]; linarith)
      calc ∑ i : Fin n, |f (T^[i.1 + 1] y₁) - f (T^[i.1 + 1] y₂)|
          < ∑ _ : Fin n, ε :=
            Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i _ ↦ hterm i
        _ = ε * (n : ℝ) := by simp [mul_comm]
  · intro hinm
    rw [isFuncAlmostWeaklyEquicontinuousInMean_iff] at hinm
    rw [isFuncAlmostWeaklyMeanEquicontinuous_iff]
    refine Filter.mem_of_superset hinm fun x hx ↦ ?_
    rw [mem_funcWeakEquicontinuousInMeanSet_iff, isFuncWeaklyEquicontinuousInMeanPt_iff] at hx
    rw [mem_funcWeakMeanEquicontinuousSet_iff, isFuncWeaklyMeanEquicontinuousPt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hb⟩ := hx (ε / 2) (half_pos hε)
    exact ⟨δ, hδ, fun y hy ↦ upperFuncWeakMeanDist_def T f x y ▸ (limsup_le_of_le
      (isCoboundedUnder_le_funcWeakMeanStep T f x y) ((eventually_ge_atTop 1).mono fun n hn ↦
        (hb y hy n hn).le)).trans_lt (half_lt_self hε)⟩

private lemma funcAlmostWME_iff_funcAlmostWEM {X : Type*} [MetricSpace X] [CompactSpace X]
    {T : X → X} (hT : Continuous T) (f : C(X, ℝ)) :
    IsFuncAlmostWeaklyMeanEquicontinuous T f ↔ IsFuncAlmostWeaklyEquicontinuousInMean T f :=
  isFuncAlmostWeaklyMeanEquicontinuous_iff_isFuncAlmostWeaklyEquicontinuousInMean hT f

namespace IsPointTransitive

/-- Appendix Theorem 5 (`main.tex:1654`): for a continuous point-transitive map on a
compact metric space, almost weak mean equicontinuity is equivalent to almost weak
equicontinuity in the mean. -/
theorem isAlmostWeaklyMeanEquicontinuous_iff_isAlmostWeaklyEquicontinuousInMean
    {X : Type*} [MetricSpace X] [CompactSpace X] {T : X → X} (hT : Continuous T)
    (htrans : Dynamics.IsPointTransitive T) :
    IsAlmostWeaklyMeanEquicontinuous T ↔ IsAlmostWeaklyEquicontinuousInMean T := by
  have := IsPointTransitive.isAlmostWeaklyMeanEquicontinuous_or_isStrongMeanSensitive
    hT htrans
  have := isAlmostWeaklyMeanEquicontinuous_not_and_isStrongMeanSensitive T
  have := IsPointTransitive.isAlmostWeaklyEquicontinuousInMean_or_isStrongSensitiveInMean
    hT htrans
  have := isAlmostWeaklyEquicontinuousInMean_not_and_isStrongSensitiveInMean T
  have := isStrongMeanSensitive_iff_isStrongSensitiveInMean hT
  tauto

/-- Appendix Theorem 6 (`main.tex:1656`): for a continuous point-transitive map on a
compact metric space and $f \in C(X, \mathbb{R})$, $f$-almost weak mean equicontinuity is
equivalent to $f$-almost weak equicontinuity in the mean. -/
theorem isFuncAlmostWeaklyMeanEquicontinuous_iff_isFuncAlmostWeaklyEquicontinuousInMean
    {X : Type*} [MetricSpace X] [CompactSpace X] {T : X → X} (hT : Continuous T)
    (_htrans : Dynamics.IsPointTransitive T) (f : C(X, ℝ)) :
    IsFuncAlmostWeaklyMeanEquicontinuous T f ↔ IsFuncAlmostWeaklyEquicontinuousInMean T f :=
  funcAlmostWME_iff_funcAlmostWEM hT f

end IsPointTransitive

private def inMeanEpsSet {X : Type*} [PseudoMetricSpace X] (T : X → X) (ε : ℝ) : Set X :=
  {x : X | ∃ δ > 0, ∀ y ∈ Metric.ball x δ, ∀ z ∈ Metric.ball x δ,
    ∀ n : ℕ, 1 ≤ n → meanOrbitalStep T n y z < ε}

private lemma isOpen_inMeanEpsSet {X : Type*} [PseudoMetricSpace X] (T : X → X) (ε : ℝ) :
    IsOpen (inMeanEpsSet T ε) := by
  refine Metric.isOpen_iff.mpr fun x ⟨δ, hδ, hb⟩ ↦ ⟨δ / 2, half_pos hδ, fun w hw ↦
    ⟨δ / 2, half_pos hδ, fun y hy z hz n hn ↦ ?_⟩⟩
  rw [Metric.mem_ball] at hw hy hz
  exact hb y ((dist_triangle y w x).trans_lt (by linarith))
    z ((dist_triangle z w x).trans_lt (by linarith)) n hn

private lemma preimage_inMeanEpsSet_subset {X : Type*} [PseudoMetricSpace X] {T : X → X}
    (hT : Continuous T) (ε : ℝ) : T ⁻¹' inMeanEpsSet T ε ⊆ inMeanEpsSet T ε := by
  rintro x ⟨η, hη, hb⟩
  have hε : 0 < ε := by
    simpa [meanOrbitalStep_def] using
      hb (T x) (Metric.mem_ball_self hη) (T x) (Metric.mem_ball_self hη) 1 le_rfl
  obtain ⟨δ₁, hδ₁, hT1⟩ := Metric.continuousAt_iff.mp hT.continuousAt η hη
  obtain ⟨δ₂, hδ₂, hT2⟩ := Metric.continuousAt_iff.mp hT.continuousAt (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy z hz n hn ↦ ?_⟩
  have hTy_lt := hT2 ((Metric.mem_ball.mp hy).trans_le (min_le_right _ _))
  have hTz_lt := hT2 ((Metric.mem_ball.mp hz).trans_le (min_le_right _ _))
  have h1 : dist (T y) (T z) < ε := by
    rw [dist_comm (T z) (T x)] at hTz_lt; linarith [dist_triangle (T y) (T x) (T z)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rcases m with _ | m
  · simpa [meanOrbitalStep_def] using h1
  · have hm1_pos : (0 : ℝ) < (m + 1 + 1 : ℕ) := by positivity
    rw [meanOrbitalStep_def, div_lt_iff₀ hm1_pos]
    have hsplit : ∑ k ∈ Finset.range (m + 1 + 1), dist (T^[k + 1] y) (T^[k + 1] z) =
        dist (T y) (T z) +
          ∑ k ∈ Finset.range (m + 1), dist (T^[k + 1] (T y)) (T^[k + 1] (T z)) := by
      rw [Finset.sum_range_succ', add_comm]; simp only [zero_add, Function.iterate_one]; rfl
    have hm_lt : meanOrbitalStep T (m + 1) (T y) (T z) < ε :=
      hb (T y) (hT1 ((Metric.mem_ball.mp hy).trans_le (min_le_left _ _)))
        (T z) (hT1 ((Metric.mem_ball.mp hz).trans_le (min_le_left _ _))) (m + 1) (by omega)
    rw [meanOrbitalStep_def, div_lt_iff₀ (by positivity : (0 : ℝ) < (m + 1 : ℕ))] at hm_lt
    rw [hsplit]
    calc dist (T y) (T z) + ∑ k ∈ Finset.range (m + 1), dist (T^[k + 1] (T y)) (T^[k + 1] (T z))
        < ε + ε * (m + 1 : ℕ) := add_lt_add h1 hm_lt
      _ = ε * (m + 1 + 1 : ℕ) := by push_cast; ring

/-- Appendix Theorem 7 (`main.tex:1658`): for a continuous point-transitive map on a
compact metric space, almost mean equicontinuity is equivalent to almost equicontinuity in the
mean. -/
theorem IsPointTransitive.isAlmostMeanEquicontinuous_iff_isAlmostEquicontinuousInMean
    {X : Type*} [MetricSpace X] [CompactSpace X] {T : X → X} (hT : Continuous T)
    (htrans : Dynamics.IsPointTransitive T) :
    IsAlmostMeanEquicontinuous T ↔ IsAlmostEquicontinuousInMean T := by
  obtain ⟨x₀, hx₀⟩ := Dynamics.isPointTransitive_iff.mp htrans
  rcases isTopologicallyTransitive_or_isolated_transitivePoint hT hx₀ with htr | ⟨hopen₀, _⟩
  · constructor
    · intro hmean
      obtain ⟨_, x₁, hx₁⟩ := isAlmostMeanEquicontinuous_iff.mp hmean
      let _ : Nonempty X := ⟨x₁⟩
      by_contra hnot
      rw [isAlmostEquicontinuousInMean_iff] at hnot; push Not at hnot
      have hnone : ∀ x : X, ¬ IsEquicontinuousInMeanPt T x := hnot htrans
      have heq : {x : X | IsEquicontinuousInMeanPt T x} =
          ⋂ m : ℕ, inMeanEpsSet T (1 / (m + 1 : ℝ)) := by
        ext x
        simp only [Set.mem_ofPred_eq, isEquicontinuousInMeanPt_iff, Set.mem_iInter, inMeanEpsSet]
        refine ⟨fun hx m ↦ ?_, fun hx ε hε ↦ ?_⟩
        · obtain ⟨δ, hδ, hb⟩ := hx (1 / (2 * (m + 1 : ℝ))) (by positivity)
          refine ⟨δ, hδ, fun y hy z hz n hn ↦ ?_⟩
          have h1 := hb y hy n hn; have h2 := hb z hz n hn
          rw [meanOrbitalStep_comm] at h1
          have hm0 : (m : ℝ) + 1 ≠ 0 := by positivity
          calc meanOrbitalStep T n y z
              ≤ meanOrbitalStep T n y x + meanOrbitalStep T n x z :=
                meanOrbitalStep_triangle T n y x z
            _ < 1 / (2 * (m + 1 : ℝ)) + 1 / (2 * (m + 1 : ℝ)) := add_lt_add h1 h2
            _ = 1 / (m + 1 : ℝ) := by field_simp [hm0]; ring
        · obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
          obtain ⟨δ, hδ, hb⟩ := hx m
          exact ⟨δ, hδ, fun y hy n hn ↦ (hb x (Metric.mem_ball_self hδ) y hy n hn).trans hm⟩
      have hemp_set : (⋂ m : ℕ, inMeanEpsSet T (1 / (m + 1 : ℝ))) = ∅ :=
        heq ▸ Set.eq_empty_iff_forall_notMem.mpr hnone
      have hex_m : ∃ m : ℕ, inMeanEpsSet T (1 / (m + 1 : ℝ)) = ∅ := by
        by_contra hno; push Not at hno
        have hres : (⋂ m : ℕ, inMeanEpsSet T (1 / (m + 1 : ℝ))) ∈ residual X := by
          rw [countable_iInter_mem]; intro m
          refine residual_of_dense_open (isOpen_inMeanEpsSet T _) ?_
          rw [dense_iff_inter_open]; intro V hVo hVne
          obtain ⟨k, y, hyV, hyS⟩ := (Dynamics.isTopologicallyTransitive_iff_preimage.mp htr)
            V (inMeanEpsSet T _) hVo hVne (isOpen_inMeanEpsSet T _) (hno m)
          have hinv : ∀ j : ℕ, T^[j] ⁻¹' inMeanEpsSet T (1 / (m + 1 : ℝ)) ⊆
              inMeanEpsSet T (1 / (m + 1 : ℝ)) := fun j ↦ Nat.rec (fun _ hx ↦ hx)
            (fun _ ih _ hx ↦ preimage_inMeanEpsSet_subset hT _
              (ih (by rwa [Set.mem_preimage, Function.iterate_succ_apply] at hx))) j
          exact ⟨y, hyV, hinv k hyS⟩
        obtain ⟨x, hx⟩ := (dense_of_mem_residual hres).nonempty
        exact absurd (hemp_set ▸ hx) (Set.notMem_empty _)
      obtain ⟨m, hm⟩ := hex_m
      have hsim : IsSensitiveInMean T := by
        refine isSensitiveInMean_iff.mpr
          ⟨1 / (2 * (m + 1 : ℝ)), by positivity, fun U hUo ⟨x, hxU⟩ ↦ ?_⟩
        obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp hUo x hxU
        have hnx : ¬ ∃ δ > 0, ∀ y ∈ Metric.ball x δ, ∀ z ∈ Metric.ball x δ,
            ∀ n : ℕ, 1 ≤ n → meanOrbitalStep T n y z < 1 / (m + 1 : ℝ) := fun hx ↦
          (hm ▸ Set.notMem_empty x) hx
        push Not at hnx
        obtain ⟨y, hy, z, hz, n, hn, hle⟩ := hnx δ hδ
        exact ⟨n, hn, y, hb hy, z, hb hz, by
          have hm0 : (0 : ℝ) < m + 1 := by positivity
          linarith [show (1 : ℝ) / (2 * (m + 1 : ℝ)) < 1 / (m + 1 : ℝ) by
            exact one_div_lt_one_div_of_lt hm0 (by linarith)]⟩
      obtain ⟨δ₀, hδ₀, hsensU⟩ :=
        isMeanSensitive_iff.mp ((isMeanSensitive_iff_isSensitiveInMean hT).mpr hsim)
      obtain ⟨δ₁, hδ₁, hball⟩ := isMeanEquicontinuousPt_iff.mp hx₁ (δ₀ / 2) (half_pos hδ₀)
      obtain ⟨y, hy, z, hz, hyz⟩ :=
        hsensU (Metric.ball x₁ δ₁) Metric.isOpen_ball ⟨x₁, Metric.mem_ball_self hδ₁⟩
      have hle_lim : limsup (fun n : ℕ ↦ meanOrbitalStep T n y z) atTop ≤
          limsup (fun n : ℕ ↦ meanOrbitalStep T n x₁ y) atTop +
            limsup (fun n : ℕ ↦ meanOrbitalStep T n x₁ z) atTop := by
        calc limsup (fun n ↦ meanOrbitalStep T n y z) atTop
            ≤ limsup (fun n ↦ meanOrbitalStep T n x₁ y + meanOrbitalStep T n x₁ z) atTop :=
              limsup_le_limsup (Eventually.of_forall fun n ↦ by
                rw [meanOrbitalStep_comm T n x₁ y]; exact meanOrbitalStep_triangle T n y x₁ z)
                (isCoboundedUnder_le_meanOrbitalStep T y z)
                (isBoundedUnder_le_add (isBoundedUnder_meanOrbitalStep T x₁ y)
                  (isBoundedUnder_meanOrbitalStep T x₁ z))
          _ ≤ limsup (fun n ↦ meanOrbitalStep T n x₁ y) atTop +
                limsup (fun n ↦ meanOrbitalStep T n x₁ z) atTop :=
              limsup_add_le (isBoundedUnder_ge_meanOrbitalStep T x₁ y)
                (isBoundedUnder_meanOrbitalStep T x₁ y)
                (isCoboundedUnder_le_meanOrbitalStep T x₁ z)
                (isBoundedUnder_meanOrbitalStep T x₁ z)
      linarith [hball y hy, hball z hz]
    · intro him
      obtain ⟨_, x, hx⟩ := isAlmostEquicontinuousInMean_iff.mp him
      refine isAlmostMeanEquicontinuous_iff.mpr ⟨htrans, x, isMeanEquicontinuousPt_iff.mpr
        fun ε hε ↦ ?_⟩
      obtain ⟨δ, hδ, hb⟩ := isEquicontinuousInMeanPt_iff.mp hx (ε / 2) (half_pos hε)
      exact ⟨δ, hδ, fun y hy ↦ (limsup_le_of_le (isCoboundedUnder_le_meanOrbitalStep T x y)
        ((eventually_ge_atTop 1).mono fun n hn ↦ (hb y hy n hn).le)).trans_lt (half_lt_self hε)⟩
  · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen₀ x₀ rfl
    have hmean₀ : IsMeanEquicontinuousPt T x₀ :=
      isMeanEquicontinuousPt_iff.mpr fun ε hε ↦ ⟨δ, hδ, fun y hy ↦ by
        have hy_eq : y = x₀ := Set.mem_singleton_iff.mp (hball hy)
        subst hy_eq; simpa [meanOrbitalStep_def] using hε⟩
    have him₀ : IsEquicontinuousInMeanPt T x₀ :=
      isEquicontinuousInMeanPt_iff.mpr fun ε hε ↦ ⟨δ, hδ, fun y hy _ _ ↦ by
        have hy_eq : y = x₀ := Set.mem_singleton_iff.mp (hball hy)
        subst hy_eq; simpa [meanOrbitalStep_def] using hε⟩
    exact iff_of_true (isAlmostMeanEquicontinuous_iff.mpr ⟨htrans, x₀, hmean₀⟩)
      (isAlmostEquicontinuousInMean_iff.mpr ⟨htrans, x₀, him₀⟩)

end AppendixThms5To7

/-! ### Appendix Theorem 4 (`main.tex:1650`): $SM_{\overline{F}} = MS_{\overline{F}}$ -/

section AppendixThm4

private lemma orbit_hit_shift_le {X : Type*} (T : X → X) (n k : ℕ) (U : Set X) (y : X) :
    (@Finset.filter (Fin n) (fun i ↦ T^[i.1 + 1] y ∈ U) (Classical.decPred _) Finset.univ).card ≤
      (@Finset.filter (Fin n) (fun i ↦ T^[i.1 + 1] (T^[k] y) ∈ U)
        (Classical.decPred _) Finset.univ).card + k := by
  classical
  let A := @Finset.filter (Fin n) (fun i ↦ T^[i.1 + 1] y ∈ U) (Classical.decPred _) Finset.univ
  let B := @Finset.filter (Fin n) (fun i ↦ T^[i.1 + 1] (T^[k] y) ∈ U)
    (Classical.decPred _) Finset.univ
  let A₁ := A.filter (fun i : Fin n ↦ i.1 < k)
  let A₂ := A.filter (fun i : Fin n ↦ k ≤ i.1)
  have hsub : A ⊆ A₁ ∪ A₂ := fun i hi ↦ by
    by_cases h : i.1 < k
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, Nat.le_of_not_lt h⟩)
  have h1 : A₁.card ≤ k :=
    (Finset.card_le_card_of_injOn Fin.val (t := Finset.range k)
      (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Fin.ext h)).trans_eq (Finset.card_range k)
  have h2 : A₂.card ≤ B.card := by
    refine Finset.card_le_card_of_injOn (fun i : Fin n ↦ ⟨i.1 - k, by omega⟩) (fun i hi ↦ ?_)
      (fun a ha b hb h ↦ ?_)
    · obtain ⟨hiA, hik⟩ := Finset.mem_filter.mp hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← Function.iterate_add_apply, show i.1 - k + 1 + k = i.1 + 1 by omega]
      exact (Finset.mem_filter.mp hiA).2
    · have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2
      have hv : a.1 - k = b.1 - k := congrArg Fin.val h
      exact Fin.ext (by omega)
  calc A.card ≤ (A₁ ∪ A₂).card := Finset.card_le_card hsub
    _ ≤ A₁.card + A₂.card := Finset.card_union_le _ _
    _ ≤ B.card + k := by omega

private lemma fSensitiveInMeanTuples_eq_fMeanSensitiveTuples_of_isTopologicallyTransitive
    {X : Type*} [MetricSpace X] [CompactSpace X] {T : X → X} (hT : Continuous T)
    (htrans : Dynamics.IsTopologicallyTransitive T) :
    fSensitiveInMeanTuples T = fMeanSensitiveTuples T := by
  classical
  refine Set.Subset.antisymm ?_ (fMeanSensitiveTuples_subset_fSensitiveInMeanTuples T)
  rintro ⟨x₁, x₂⟩ hx
  simp only [mem_fSensitiveInMeanTuples_iff, isFSensitiveInMeanTuple_iff] at hx
  simp only [mem_fMeanSensitiveTuples_iff, isFMeanSensitiveTuple_iff]
  refine ⟨hx.1, fun ε hε ↦ ?_⟩
  let ε₀ : ℝ := min ε (dist x₁ x₂ / 8)
  have hdx_pos : 0 < dist x₁ x₂ := dist_pos.mpr hx.1
  have hε₀ : 0 < ε₀ := lt_min hε (by positivity)
  obtain ⟨c, hc, hSM⟩ := hx.2 ε₀ hε₀
  refine ⟨c / 2, half_pos hc, fun U hUo hUne ↦ ?_⟩
  have hstep : ∀ (V W : Set X) (m₀ : ℕ), IsOpen V → V.Nonempty → IsOpen W → W.Nonempty →
      ∃ (V' W' : Set X) (m' : ℕ), IsOpen V' ∧ V'.Nonempty ∧ IsOpen W' ∧ W'.Nonempty ∧
        closure V' ⊆ V ∧ closure W' ⊆ W ∧ m₀ < m' ∧
        ∀ z₁ ∈ closure V', ∀ z₂ ∈ closure W',
          3 * c / 4 <
            (permHitCount T m' (Metric.ball x₁ ε₀) (Metric.ball x₂ ε₀) z₁ z₂ : ℝ) / (m' : ℝ) := by
    intro V W m₀ hVo hVne hWo hWne
    obtain ⟨k, p, hpV, hpkW⟩ :=
      (Dynamics.isTopologicallyTransitive_iff_preimage.mp htrans) V W hVo hVne hWo hWne
    let O : Set X := V ∩ T^[k] ⁻¹' W
    have hOo : IsOpen O := hVo.inter (hWo.preimage (hT.iterate k))
    have hpO : p ∈ O := ⟨hpV, hpkW⟩
    let N : ℕ := max m₀ (Nat.ceil (4 * (k : ℝ) / c) + 1)
    let O' : Set X :=
      O ∩ ⋂ i ∈ Finset.Icc 1 N, {y : X | dist (T^[i] y) (T^[i] p) < dist x₁ x₂ / 4}
    have hO'o : IsOpen O' := hOo.inter (isOpen_biInter_finset fun i _ ↦
      isOpen_lt ((hT.iterate i).dist continuous_const) continuous_const)
    have hpO' : p ∈ O' := ⟨hpO, Set.mem_iInter₂.mpr fun i _ ↦ by
      rw [Set.mem_ofPred_eq, dist_self]; positivity⟩
    obtain ⟨m', hm'1, y₁, hy₁, y₂, hy₂, hgt⟩ := hSM O' hO'o ⟨p, hpO'⟩
    have hm'_gt_N : N < m' := by
      by_contra hle; have hm'N : m' ≤ N := Nat.le_of_not_lt hle
      have hcnt0 : permHitCount T m' (Metric.ball x₁ ε₀) (Metric.ball x₂ ε₀) y₁ y₂ = 0 := by
        rw [permHitCount_def]
        refine Nat.eq_zero_of_le_zero
          ((Finset.inf'_le _ (Finset.mem_univ (Equiv.refl (Fin m')))).trans_eq ?_)
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro i hi
        obtain ⟨_, h1, h2⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ i).mp hi
        have hi_icc : i.1 + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hy1p : dist (T^[i.1 + 1] y₁) (T^[i.1 + 1] p) < dist x₁ x₂ / 4 :=
          Set.mem_iInter₂.mp hy₁.2 _ hi_icc
        have hy2p : dist (T^[i.1 + 1] y₂) (T^[i.1 + 1] p) < dist x₁ x₂ / 4 :=
          Set.mem_iInter₂.mp hy₂.2 _ hi_icc
        have h1' : dist x₁ (T^[i.1 + 1] y₁) < dist x₁ x₂ / 8 := by
          rw [dist_comm]; exact (Metric.mem_ball.mp h1).trans_le (min_le_right _ _)
        dsimp only [Equiv.refl_apply] at h2
        have h2' : dist (T^[i.1 + 1] y₂) x₂ < dist x₁ x₂ / 8 :=
          (Metric.mem_ball.mp h2).trans_le (min_le_right _ _)
        have htri := dist_triangle4 x₁ (T^[i.1 + 1] y₁) (T^[i.1 + 1] p) x₂
        have htri2 := dist_triangle (T^[i.1 + 1] p) (T^[i.1 + 1] y₂) x₂
        rw [dist_comm (T^[i.1 + 1] p) (T^[i.1 + 1] y₂)] at htri2
        linarith
      rw [hcnt0, Nat.cast_zero, zero_div] at hgt; exact (hc.trans hgt).false
    have hm₀_lt : m₀ < m' := (le_max_left _ _).trans_lt hm'_gt_N
    have hk_lt : (k : ℝ) < (c / 4) * (m' : ℝ) := by
      have h1 : 4 * (k : ℝ) / c < (m' : ℝ) := by
        have hceil : 4 * (k : ℝ) / c < (Nat.ceil (4 * (k : ℝ) / c) + 1 : ℕ) := by
          push_cast; linarith [Nat.le_ceil (4 * (k : ℝ) / c)]
        exact hceil.trans_le (Nat.cast_le.mpr ((le_max_right _ _).trans hm'_gt_N.le))
      have hmul : 4 * (k : ℝ) < (m' : ℝ) * c := (div_lt_iff₀ hc).mp h1
      linarith
    let w₂ : X := T^[k] y₂
    have hy₁V : y₁ ∈ V := hy₁.1.1
    have hw₂W : w₂ ∈ W := hy₂.1.2
    let A₁ := @Finset.filter (Fin m') (fun i ↦ T^[i.1 + 1] y₁ ∈ Metric.ball x₁ ε₀)
      (Classical.decPred _) Finset.univ
    let A₂ := @Finset.filter (Fin m') (fun j ↦ T^[j.1 + 1] y₂ ∈ Metric.ball x₂ ε₀)
      (Classical.decPred _) Finset.univ
    let B₂ := @Finset.filter (Fin m') (fun j ↦ T^[j.1 + 1] w₂ ∈ Metric.ball x₂ ε₀)
      (Classical.decPred _) Finset.univ
    have hm'_pos : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr hm'1
    have hA_gt : (1 + c) * (m' : ℝ) < (A₁.card : ℝ) + (A₂.card : ℝ) := by
      rw [permHitCount_eq_sub] at hgt
      have hpos_sub : 0 < A₁.card + A₂.card - m' := by
        by_contra h0; rw [Nat.eq_zero_of_le_zero (not_lt.mp h0), Nat.cast_zero, zero_div] at hgt
        exact (hc.trans hgt).false
      have hlt_mul := (lt_div_iff₀ hm'_pos).mp hgt
      have hnat : ((A₁.card + A₂.card - m' : ℕ) : ℝ) =
          (A₁.card : ℝ) + (A₂.card : ℝ) - (m' : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add]
      linarith
    have hshift_A₂ : A₂.card ≤ B₂.card + k := orbit_hit_shift_le T m' k (Metric.ball x₂ ε₀) y₂
    have hAB_gt : (1 + 3 * c / 4) * (m' : ℝ) < (A₁.card : ℝ) + (B₂.card : ℝ) := by
      have hreal : (A₂.card : ℝ) ≤ (B₂.card : ℝ) + (k : ℝ) := by exact_mod_cast hshift_A₂
      linarith
    let U₁ : Set X := V ∩ ⋂ (i : Fin m'),
      if T^[i.1 + 1] y₁ ∈ Metric.ball x₁ ε₀ then T^[i.1 + 1] ⁻¹' Metric.ball x₁ ε₀ else Set.univ
    let U₂ : Set X := W ∩ ⋂ (j : Fin m'),
      if T^[j.1 + 1] w₂ ∈ Metric.ball x₂ ε₀ then T^[j.1 + 1] ⁻¹' Metric.ball x₂ ε₀ else Set.univ
    have hU₁o : IsOpen U₁ := hVo.inter (isOpen_iInter_of_finite fun i ↦ by
      split_ifs; exacts [Metric.isOpen_ball.preimage (hT.iterate (i.1 + 1)), isOpen_univ])
    have hU₂o : IsOpen U₂ := hWo.inter (isOpen_iInter_of_finite fun j ↦ by
      split_ifs; exacts [Metric.isOpen_ball.preimage (hT.iterate (j.1 + 1)), isOpen_univ])
    have hy₁U₁ : y₁ ∈ U₁ :=
      ⟨hy₁V, Set.mem_iInter.mpr fun i ↦ by split_ifs with h; exacts [h, trivial]⟩
    have hw₂U₂ : w₂ ∈ U₂ :=
      ⟨hw₂W, Set.mem_iInter.mpr fun j ↦ by split_ifs with h; exacts [h, trivial]⟩
    obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.isOpen_iff.mp hU₁o y₁ hy₁U₁
    obtain ⟨δ₂, hδ₂, hsub₂⟩ := Metric.isOpen_iff.mp hU₂o w₂ hw₂U₂
    refine ⟨Metric.ball y₁ (δ₁ / 2), Metric.ball w₂ (δ₂ / 2), m',
      Metric.isOpen_ball, ⟨y₁, Metric.mem_ball_self (half_pos hδ₁)⟩,
      Metric.isOpen_ball, ⟨w₂, Metric.mem_ball_self (half_pos hδ₂)⟩,
      ?_, ?_, hm₀_lt, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
    · exact (Metric.closure_ball_subset_closedBall.trans
        (Metric.closedBall_subset_ball (half_lt_self hδ₁))).trans
        (hsub₁.trans Set.inter_subset_left)
    · exact (Metric.closure_ball_subset_closedBall.trans
        (Metric.closedBall_subset_ball (half_lt_self hδ₂))).trans
        (hsub₂.trans Set.inter_subset_left)
    · have hz₁U₁ : z₁ ∈ U₁ := hsub₁ (Metric.closedBall_subset_ball (half_lt_self hδ₁)
        (Metric.closure_ball_subset_closedBall hz₁))
      have hz₂U₂ : z₂ ∈ U₂ := hsub₂ (Metric.closedBall_subset_ball (half_lt_self hδ₂)
        (Metric.closure_ball_subset_closedBall hz₂))
      have hcard₁ : A₁.card ≤ (@Finset.filter (Fin m')
          (fun i ↦ T^[i.1 + 1] z₁ ∈ Metric.ball x₁ ε₀) (Classical.decPred _) Finset.univ).card :=
        Finset.card_le_card fun i hi ↦ by
          have hi1 : T^[i.1 + 1] y₁ ∈ Metric.ball x₁ ε₀ := (Finset.mem_filter.mp hi).2
          have hmem := Set.mem_iInter.mp hz₁U₁.2 i
          split_ifs at hmem
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
      have hcard₂ : B₂.card ≤ (@Finset.filter (Fin m')
          (fun j ↦ T^[j.1 + 1] z₂ ∈ Metric.ball x₂ ε₀) (Classical.decPred _) Finset.univ).card :=
        Finset.card_le_card fun j hj ↦ by
          have hj2 : T^[j.1 + 1] w₂ ∈ Metric.ball x₂ ε₀ := (Finset.mem_filter.mp hj).2
          have hmem := Set.mem_iInter.mp hz₂U₂.2 j
          split_ifs at hmem
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
      rw [permHitCount_eq_sub, lt_div_iff₀ hm'_pos]
      have hle_sum : m' ≤ (@Finset.filter (Fin m')
          (fun i ↦ T^[i.1 + 1] z₁ ∈ Metric.ball x₁ ε₀) (Classical.decPred _) Finset.univ).card +
          (@Finset.filter (Fin m')
          (fun j ↦ T^[j.1 + 1] z₂ ∈ Metric.ball x₂ ε₀) (Classical.decPred _) Finset.univ).card := by
        have hm'_lt_sum : (m' : ℝ) < (A₁.card : ℝ) + (B₂.card : ℝ) :=
          lt_of_le_of_lt (by nlinarith) hAB_gt
        have : m' < A₁.card + B₂.card := by exact_mod_cast hm'_lt_sum
        omega
      rw [Nat.cast_sub hle_sum, Nat.cast_add]
      have hc1 := Nat.cast_le (α := ℝ).mpr hcard₁
      have hc2 := Nat.cast_le (α := ℝ).mpr hcard₂
      linarith
  let P (d : Set X × Set X × ℕ) : Prop := IsOpen d.1 ∧ d.1.Nonempty ∧ IsOpen d.2.1 ∧ d.2.1.Nonempty
  let next (d : {d : Set X × Set X × ℕ // P d}) : {d' : Set X × Set X × ℕ // P d'} :=
    let ex := hstep d.1.1 d.1.2.1 d.1.2.2 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2
    let h := ex.choose_spec.choose_spec.choose_spec
    ⟨(ex.choose, ex.choose_spec.choose, ex.choose_spec.choose_spec.choose),
      h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  let seq : ℕ → {d : Set X × Set X × ℕ // P d} :=
    Nat.rec ⟨(U, U, 0), hUo, hUne, hUo, hUne⟩ (fun _ cur ↦ next cur)
  let V : ℕ → Set X := fun r ↦ (seq r).1.1
  let W : ℕ → Set X := fun r ↦ (seq r).1.2.1
  let m : ℕ → ℕ := fun r ↦ (seq r).1.2.2
  have hnext_spec : ∀ r : ℕ, closure (V (r + 1)) ⊆ V r ∧ closure (W (r + 1)) ⊆ W r ∧
      m r < m (r + 1) ∧ ∀ z₁ ∈ closure (V (r + 1)), ∀ z₂ ∈ closure (W (r + 1)),
        3 * c / 4 <
          (permHitCount T (m (r + 1)) (Metric.ball x₁ ε₀) (Metric.ball x₂ ε₀) z₁ z₂ : ℝ) /
            (m (r + 1) : ℝ) := fun r ↦
    (hstep (seq r).1.1 (seq r).1.2.1 (seq r).1.2.2 (seq r).2.1 (seq r).2.2.1
      (seq r).2.2.2.1 (seq r).2.2.2.2).choose_spec.choose_spec.choose_spec.2.2.2.2
  have hm_ge : ∀ r : ℕ, r ≤ m r := fun r ↦ by
    induction r with
    | zero => exact Nat.zero_le _
    | succ r ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hnext_spec r).2.2.1)
  obtain ⟨z₁, hz₁⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun r ↦ closure (V (r + 1))) (fun r ↦ (hnext_spec (r + 1)).1.trans subset_closure)
    (fun r ↦ (seq (r + 1)).2.2.1.mono subset_closure) isClosed_closure.isCompact
    (fun _ ↦ isClosed_closure)
  obtain ⟨z₂, hz₂⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun r ↦ closure (W (r + 1))) (fun r ↦ (hnext_spec (r + 1)).2.1.trans subset_closure)
    (fun r ↦ (seq (r + 1)).2.2.2.2.mono subset_closure) isClosed_closure.isCompact
    (fun _ ↦ isClosed_closure)
  have hz₁U : z₁ ∈ U := (hnext_spec 0).1 (Set.mem_iInter.mp hz₁ 0)
  have hz₂U : z₂ ∈ U := (hnext_spec 0).2.1 (Set.mem_iInter.mp hz₂ 0)
  have hfreq : ∃ᶠ n in atTop, 3 * c / 4 ≤
      (permHitCount T n (Metric.ball x₁ ε) (Metric.ball x₂ ε) z₁ z₂ : ℝ) / (n : ℝ) :=
    frequently_atTop.mpr fun N ↦ by
      refine ⟨m (N + 1), le_trans (Nat.le_succ N) (hm_ge (N + 1)), ?_⟩
      have hgt0 := (hnext_spec N).2.2.2 z₁ (Set.mem_iInter.mp hz₁ N) z₂ (Set.mem_iInter.mp hz₂ N)
      have hmono := permHitCount_mono T (m (N + 1))
        (Metric.ball_subset_ball (x := x₁) (min_le_left ε (dist x₁ x₂ / 8)))
        (Metric.ball_subset_ball (x := x₂) (min_le_left ε (dist x₁ x₂ / 8))) z₁ z₂
      exact hgt0.le.trans
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hmono) (Nat.cast_nonneg (m (N + 1))))
  have hbd := isBoundedUnder_div_nat
    (fun n ↦ permHitCount T n (Metric.ball x₁ ε) (Metric.ball x₂ ε) z₁ z₂)
    (fun n ↦ permHitCount_le_n T n _ _ z₁ z₂)
  exact ⟨z₁, hz₁U, z₂, hz₂U, (by linarith : c / 2 < 3 * c / 4).trans_le
    (le_limsup_of_frequently_le hfreq hbd)⟩

/-- Appendix Theorem 4 (equality strengthening, `main.tex:1650`): for every continuous
point-transitive map on a compact metric space, $SM_{\overline{F}}(X, T) =
MS_{\overline{F}}(X, T)$. -/
theorem IsPointTransitive.fSensitiveInMeanTuples_eq_fMeanSensitiveTuples {X : Type*}
    [MetricSpace X] [CompactSpace X] {T : X → X} (hT : Continuous T)
    (htrans : Dynamics.IsPointTransitive T) :
    fSensitiveInMeanTuples T = fMeanSensitiveTuples T := by
  obtain ⟨x₀, hx₀⟩ := Dynamics.isPointTransitive_iff.mp htrans
  rcases isTopologicallyTransitive_or_isolated_transitivePoint hT hx₀ with htr | ⟨hopen₀, _⟩
  · exact fSensitiveInMeanTuples_eq_fMeanSensitiveTuples_of_isTopologicallyTransitive hT htr
  · classical
    have hSM : fSensitiveInMeanTuples T = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun ⟨x₁, x₂⟩ hx ↦ by
      simp only [mem_fSensitiveInMeanTuples_iff, isFSensitiveInMeanTuple_iff] at hx
      let r : ℝ := dist x₁ x₂ / 4
      have hr : 0 < r := div_pos (dist_pos.mpr hx.1) (by norm_num)
      obtain ⟨c, hc, hU⟩ := hx.2 r hr
      obtain ⟨m, _, y₁, hy₁, y₂, hy₂, hgt⟩ := hU {x₀} hopen₀ ⟨x₀, rfl⟩
      rw [Set.mem_singleton_iff] at hy₁ hy₂; rw [hy₁, hy₂] at hgt
      let A₁ := @Finset.filter (Fin m) (fun i ↦ T^[i.1 + 1] x₀ ∈ Metric.ball x₁ r)
        (Classical.decPred _) Finset.univ
      let A₂ := @Finset.filter (Fin m) (fun j ↦ T^[j.1 + 1] x₀ ∈ Metric.ball x₂ r)
        (Classical.decPred _) Finset.univ
      have hdisj : Disjoint A₁ A₂ := Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
        have h1 := (Finset.mem_filter.mp hi1).2
        have h2 := (Finset.mem_filter.mp hi2).2
        rw [Metric.mem_ball, dist_comm] at h1; rw [Metric.mem_ball] at h2
        dsimp only [r] at h1 h2
        linarith [dist_triangle x₁ (T^[i.1 + 1] x₀) x₂, dist_pos.mpr hx.1]
      have hcard_le : A₁.card + A₂.card ≤ m := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
      rw [permHitCount_eq_sub] at hgt
      change c < ((A₁.card + A₂.card - m : ℕ) : ℝ) / (m : ℝ) at hgt
      rw [Nat.sub_eq_zero_of_le hcard_le, Nat.cast_zero, zero_div] at hgt
      exact hc.not_ge hgt.le
    exact Set.Subset.antisymm (hSM ▸ Set.empty_subset _)
      (fMeanSensitiveTuples_subset_fSensitiveInMeanTuples T)

/-- Appendix Theorem 4 (`main.tex:1650`): for every continuous point-transitive map on a
compact metric space, $SM_{\overline{F}}(X, T) \neq \emptyset$ if and only if
$MS_{\overline{F}}(X, T) \neq \emptyset$. -/
theorem IsPointTransitive.fSensitiveInMeanTuples_nonempty_iff {X : Type*} [MetricSpace X]
    [CompactSpace X] {T : X → X} (hT : Continuous T)
    (htrans : Dynamics.IsPointTransitive T) :
    (fSensitiveInMeanTuples T).Nonempty ↔ (fMeanSensitiveTuples T).Nonempty := by
  rw [IsPointTransitive.fSensitiveInMeanTuples_eq_fMeanSensitiveTuples hT htrans]

end AppendixThm4

/-! ### Intended-Domain Non-Vacuity Benchmarks -/

section Benchmarks

private lemma circleRotHomeomorph_iterate_apply (α x : UnitAddCircle) (n : ℕ) :
    (Dynamics.circleRotHomeomorph α)^[n] x = x + n • α := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Dynamics.circleRotHomeomorph_apply,
      add_nsmul, one_nsmul, add_assoc]

/-- Forward-orbit minimality (`Dynamics.IsMinimalMap`) of irrational circle rotations
`Dynamics.circleRotHomeomorph (α : UnitAddCircle)`. -/
theorem isMinimalMap_circleRotHomeomorph_of_irrational {α : ℝ} (hα : Irrational α) :
    Dynamics.IsMinimalMap (⇑(Dynamics.circleRotHomeomorph (α : UnitAddCircle))) := by
  rw [Dynamics.isMinimalMap_iff]; intro x
  rw [Dynamics.isTransitivePoint_iff, Metric.dense_iff]; intro y ε hε
  have hdense : DenseRange (fun k : ℤ ↦ k • (α : UnitAddCircle)) := by
    let _ : AddAction ℤ UnitAddCircle := Dynamics.circleRotAddAction (α : UnitAddCircle)
    have hmin_act : AddAction.IsMinimal ℤ UnitAddCircle :=
      Dynamics.isMinimal_circleRotAddAction hα
    have horb : AddAction.orbit ℤ (0 : UnitAddCircle) =
        Set.range (fun k : ℤ ↦ k • (α : UnitAddCircle)) := by
      ext w
      refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩⟩
      · rw [← hk]
        change k • (α : UnitAddCircle) = (Dynamics.circleRotHomeomorph (α : UnitAddCircle) ^ k) 0
        rw [Dynamics.circleRotHomeomorph_zpow_apply, zero_add]
      · rw [← hk]
        change (Dynamics.circleRotHomeomorph (α : UnitAddCircle) ^ k) 0 = k • (α : UnitAddCircle)
        rw [Dynamics.circleRotHomeomorph_zpow_apply, zero_add]
    simpa [DenseRange, horb] using hmin_act.dense_orbit 0
  obtain ⟨k, hk⟩ :=
    (Metric.denseRange_iff.mp hdense) (y - x) (ε / 2) (half_pos hε)
  have hxk : dist (x + k • (α : UnitAddCircle)) y < ε / 2 := by
    rw [dist_comm, dist_eq_norm,
      show y - (x + k • (α : UnitAddCircle)) = (y - x) - k • (α : UnitAddCircle) by abel,
      ← dist_eq_norm]
    exact hk
  rcases le_or_gt (0 : ℤ) k with hk_nonneg | hk_neg
  · refine ⟨(Dynamics.circleRotHomeomorph (α : UnitAddCircle))^[k.toNat] x, ?_, k.toNat, rfl⟩
    rw [Metric.mem_ball, circleRotHomeomorph_iterate_apply,
      ← natCast_zsmul (α : UnitAddCircle) k.toNat, Int.toNat_of_nonneg hk_nonneg]
    exact hxk.trans (half_lt_self hε)
  · obtain ⟨z, _, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq
      (fun m : ℕ ↦ Set.mem_univ (m • (α : UnitAddCircle)))
    obtain ⟨j₀, hj₀_all⟩ := Metric.tendsto_atTop.mp hlim (ε / 4) (by positivity)
    have hj₀ : dist (φ j₀ • (α : UnitAddCircle)) z < ε / 4 := hj₀_all j₀ le_rfl
    obtain ⟨j₁, hj₁_all⟩ := Filter.eventually_atTop.mp
      (hφ.tendsto_atTop.eventually_ge_atTop ((-k).toNat + φ j₀))
    let j : ℕ := max j₀ j₁
    have hj_dist : dist (φ j • (α : UnitAddCircle)) z < ε / 4 := hj₀_all j (le_max_left _ _)
    have hj_ge : (-k).toNat + φ j₀ ≤ φ j := hj₁_all j (le_max_right _ _)
    let m : ℕ := φ j - φ j₀
    let n : ℕ := m - (-k).toNat
    have hm_ge : (-k).toNat ≤ m := by omega
    have hn_z : (n : ℤ) = (m : ℤ) + k := by omega
    have hm_dist : dist (m • (α : UnitAddCircle)) 0 < ε / 2 := by
      have hsub : (m : ℕ) • (α : UnitAddCircle) = φ j • (α : UnitAddCircle) -
          φ j₀ • (α : UnitAddCircle) :=
        eq_sub_of_add_eq (by rw [← add_nsmul, Nat.sub_add_cancel (by omega : φ j₀ ≤ φ j)])
      rw [hsub, dist_zero_right, ← dist_eq_norm]
      rw [dist_comm] at hj₀
      exact (dist_triangle (φ j • (α : UnitAddCircle)) z (φ j₀ • (α : UnitAddCircle))).trans_lt
        (by linarith)
    refine ⟨(Dynamics.circleRotHomeomorph (α : UnitAddCircle))^[n] x, ?_, n, rfl⟩
    rw [Metric.mem_ball, circleRotHomeomorph_iterate_apply]
    have hsum : x + n • (α : UnitAddCircle) = (x + k • (α : UnitAddCircle)) +
        m • (α : UnitAddCircle) := by
      rw [← natCast_zsmul (α : UnitAddCircle) n, hn_z, add_zsmul, natCast_zsmul]; abel
    rw [hsum]
    have htri := dist_triangle ((x + k • (α : UnitAddCircle)) + m • (α : UnitAddCircle))
      (x + k • (α : UnitAddCircle)) y
    have hshift_dist : dist ((x + k • (α : UnitAddCircle)) + m • (α : UnitAddCircle))
        (x + k • (α : UnitAddCircle)) = dist (m • (α : UnitAddCircle)) 0 := by
      simp [dist_eq_norm]
    linarith

/-- Intended-domain equicontinuous minimal benchmark: for any irrational $\alpha \in \mathbb{R}$,
the circle rotation `Dynamics.circleRotHomeomorph (α : UnitAddCircle)` is minimal, weakly mean
equicontinuous, weakly equicontinuous in the mean, weakly density-equicontinuous, $f$-weakly mean
equicontinuous for every $f \in C(\mathbb{T}, \mathbb{R})$, and has empty sensitive tuple sets
$WSM_{\overline{F}}$, $MS_{\overline{F}}$, $SM_{\overline{F}}$, and $DS_{\overline{F}}$. -/
theorem circleRotHomeomorph_irrational_benchmark {α : ℝ} (hα : Irrational α) :
    let T : UnitAddCircle → UnitAddCircle := ⇑(Dynamics.circleRotHomeomorph (α : UnitAddCircle))
    Dynamics.IsMinimalMap T ∧
      IsWeaklyMeanEquicontinuous T ∧
      IsWeaklyEquicontinuousInMean T ∧
      IsWeaklyDensityEquicontinuous T ∧
      (∀ f : C(UnitAddCircle, ℝ), IsFuncWeaklyMeanEquicontinuous T f) ∧
      weaklyFSensitiveInMeanTuples T = ∅ ∧
      fMeanSensitiveTuples T = ∅ ∧
      fSensitiveInMeanTuples T = ∅ ∧
      densityFSensitiveTuples T = ∅ := by
  intro T
  have hT_cont : Continuous T := (Dynamics.circleRotHomeomorph (α : UnitAddCircle)).continuous
  have hmin : Dynamics.IsMinimalMap T := isMinimalMap_circleRotHomeomorph_of_irrational hα
  have hdist_iter : ∀ (k : ℕ) (x y : UnitAddCircle), dist (T^[k] x) (T^[k] y) = dist x y := by
    intro k x y
    change dist ((Dynamics.circleRotHomeomorph (α : UnitAddCircle))^[k] x)
      ((Dynamics.circleRotHomeomorph (α : UnitAddCircle))^[k] y) = dist x y
    rw [circleRotHomeomorph_iterate_apply, circleRotHomeomorph_iterate_apply, dist_add_right]
  have hstep_le : ∀ (n : ℕ) (x y : UnitAddCircle), weakMeanStep T n x y ≤ dist x y := by
    intro n x y
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [weakMeanStep_zero]
    · rw [weakMeanStep_def, permDistSum_def, div_le_iff₀ (Nat.cast_pos.mpr hn)]
      refine (Finset.inf'_le _ (Finset.mem_univ (Equiv.refl (Fin n)))).trans_eq ?_
      rw [Finset.sum_congr rfl fun i _ ↦ by rw [Equiv.refl_apply, hdist_iter],
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have hWME : IsWeaklyMeanEquicontinuous T :=
    isWeaklyMeanEquicontinuous_iff.mpr fun x ↦ isWeaklyMeanEquicontinuousPt_iff.mpr fun ε hε ↦
      ⟨ε, hε, fun y hy ↦ (upperWeakMeanDist_def T x y ▸ limsup_le_of_le
        (isCoboundedUnder_le_weakMeanStep T x y)
        (Eventually.of_forall fun n ↦ hstep_le n x y)).trans_lt
        (by simpa [Metric.mem_ball, dist_comm] using hy)⟩
  have hWEM : IsWeaklyEquicontinuousInMean T :=
    (isWeaklyMeanEquicontinuous_iff_isWeaklyEquicontinuousInMean hT_cont).mp hWME
  have hWDE : IsWeaklyDensityEquicontinuous T := by
    rw [isWeaklyDensityEquicontinuous_iff, isWeaklyDensityTEquicontinuous_iff, sub_self]
    refine fun ε hε ↦ ⟨ε, hε, fun x y hxy ↦ ?_⟩
    have hcnt0 : ∀ n : ℕ, permExceedCount T n ε x y = 0 := fun n ↦ by
      rw [permExceedCount_def]
      refine Nat.eq_zero_of_le_zero
        ((Finset.inf'_le _ (Finset.mem_univ (Equiv.refl (Fin n)))).trans_eq ?_)
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro i hi
      obtain ⟨_, hi'⟩ := Finset.mem_filter.mp hi
      dsimp only [Equiv.refl_apply] at hi'; rw [hdist_iter] at hi'
      exact lt_asymm hxy hi'
    simp [hcnt0]
  have hWSM := IsWeaklyMeanEquicontinuous.weaklyFSensitiveInMeanTuples_eq_empty hT_cont hWME
  have hSM : fSensitiveInMeanTuples T = ∅ := Set.eq_empty_of_subset_empty
    ((fSensitiveInMeanTuples_subset_weaklyFSensitiveInMeanTuples T).trans hWSM.subset)
  have hMS : fMeanSensitiveTuples T = ∅ := Set.eq_empty_of_subset_empty
    ((fMeanSensitiveTuples_subset_fSensitiveInMeanTuples T).trans hSM.subset)
  have hDS : densityFSensitiveTuples T = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun ⟨x₁, x₂⟩ hx ↦ ?_
    simp only [mem_densityFSensitiveTuples_iff, isDensityFSensitiveTuple_iff] at hx
    let r : ℝ := dist x₁ x₂ / 4
    have hr : 0 < r := div_pos (dist_pos.mpr hx.1) (by norm_num)
    obtain ⟨y₁, hy₁, y₂, hy₂, hlim⟩ := hx.2 r hr (Metric.ball (0 : UnitAddCircle) r)
      Metric.isOpen_ball ⟨0, Metric.mem_ball_self hr⟩
    have hcnt0 : ∀ n : ℕ, permHitCount T n (Metric.ball x₁ r) (Metric.ball x₂ r) y₁ y₂ = 0 :=
      fun n ↦ by
        rw [permHitCount_def]
        refine Nat.eq_zero_of_le_zero
          ((Finset.inf'_le _ (Finset.mem_univ (Equiv.refl (Fin n)))).trans_eq ?_)
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro i hi
        obtain ⟨_, h1, h2⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ i).mp hi
        dsimp only [Equiv.refl_apply] at h2; rw [Metric.mem_ball] at h1 h2 hy₁ hy₂
        have h12 : dist y₁ y₂ < 2 * r := by rw [dist_comm] at hy₂; linarith [dist_triangle y₁ 0 y₂]
        rw [← hdist_iter (i.1 + 1) y₁ y₂] at h12; rw [dist_comm] at h1
        have hr_eq : 4 * r = dist x₁ x₂ := by dsimp [r]; ring
        linarith [dist_triangle4 x₁ (T^[i.1 + 1] y₁) (T^[i.1 + 1] y₂) x₂, hr_eq]
    simp [hcnt0] at hlim
  exact ⟨hmin, hWME, hWEM, hWDE, fun f ↦ hWME.isFuncWeaklyMeanEquicontinuous f,
    hWSM, hMS, hSM, hDS⟩

private lemma dist_piBool_le_pow_of_agree {s₁ s₂ : ℕ → Bool} {N : ℕ}
    (hagree : ∀ k ≤ N, s₁ k = s₂ k) :
    let _ : MetricSpace Bool := Dynamics.boolDiscreteMetricSpace
    let _ : MetricSpace (ℕ → Bool) := PiCountable.metricSpace
    dist s₁ s₂ ≤ (2⁻¹ : ℝ) ^ N := by
  intro _ _
  rw [PiCountable.dist_eq_tsum]
  let g : ℕ → ℝ := fun k ↦ if k ≤ N then 0 else (2⁻¹ : ℝ) ^ k
  have hg_sum : Summable g :=
    @Summable.of_nonneg_of_le ℕ (fun k ↦ (2⁻¹ : ℝ) ^ k) g
      (fun k ↦ by dsimp [g]; split_ifs <;> positivity)
      (fun k ↦ by dsimp [g]; split_ifs <;> [exact pow_nonneg (by norm_num) k; exact le_rfl])
      (by simpa only [one_div] using summable_geometric_two)
  have hle : ∑' k : ℕ, min ((2⁻¹ : ℝ) ^ Encodable.encode k) (dist (s₁ k) (s₂ k)) ≤
      ∑' k : ℕ, g k :=
    (PiCountable.dist_summable s₁ s₂).tsum_le_tsum (fun k ↦ by
      dsimp [g]; split_ifs with hk
      · simp [hagree k hk]
      · exact min_le_left _ _) hg_sum
  have hzero : ∑ k ∈ Finset.range (N + 1), g k = 0 := Finset.sum_eq_zero fun k hk ↦ by
    simp [g, Nat.le_of_lt_succ (Finset.mem_range.mp hk)]
  have htail : ∑' k : ℕ, g (k + (N + 1)) = (2⁻¹ : ℝ) ^ (N + 1) * ∑' k : ℕ, (2⁻¹ : ℝ) ^ k := by
    rw [← tsum_mul_left]
    exact tsum_congr fun k ↦ by
      have hgt : ¬(k + (N + 1) ≤ N) := by omega
      simp [g, hgt, pow_add, mul_comm]
  refine hle.trans_eq ?_
  rw [← hg_sum.sum_add_tsum_nat_add (N + 1), hzero, zero_add, htail,
    show (∑' k : ℕ, (2⁻¹ : ℝ) ^ k) = 2 from by simpa only [one_div] using tsum_geometric_two]
  ring

/-- Intended-domain chaotic transitive benchmark: on Cantor space `ℕ → Bool` equipped with
`Dynamics.boolDiscreteMetricSpace` and `PiCountable.metricSpace`, the one-sided full $2$-shift
$T(s)(n) = s(n + 1)$ is topologically transitive, strong mean sensitive, strong sensitive in the
mean, weakly $\overline{F}$-sensitive in the mean, density $\overline{F}$-sensitive, and contains
$(\mathrm{const}\ \mathrm{false}, \mathrm{const}\ \mathrm{true}) \in MS_{\overline{F}}$ (so all
four sensitive tuple sets $MS_{\overline{F}}, SM_{\overline{F}}, WSM_{\overline{F}},
DS_{\overline{F}}$ are nonempty). -/
theorem fullShiftBool_chaotic_benchmark :
    let _ : MetricSpace Bool := Dynamics.boolDiscreteMetricSpace
    let _ : MetricSpace (ℕ → Bool) := PiCountable.metricSpace
    let T : (ℕ → Bool) → (ℕ → Bool) := fun s n ↦ s (n + 1)
    Dynamics.IsTopologicallyTransitive T ∧
      IsStrongMeanSensitive T ∧
      IsStrongSensitiveInMean T ∧
      IsWeaklyFSensitiveInMean T ∧
      IsDensityFSensitive T ∧
      (Function.const ℕ false, Function.const ℕ true) ∈ fMeanSensitiveTuples T ∧
      (fMeanSensitiveTuples T).Nonempty ∧
      (fSensitiveInMeanTuples T).Nonempty ∧
      (weaklyFSensitiveInMeanTuples T).Nonempty ∧
      (densityFSensitiveTuples T).Nonempty := by
  classical
  let _ : MetricSpace Bool := Dynamics.boolDiscreteMetricSpace
  let _ : MetricSpace (ℕ → Bool) := PiCountable.metricSpace
  let T : (ℕ → Bool) → (ℕ → Bool) := fun s n ↦ s (n + 1)
  have hT_iter : ∀ (k : ℕ) (s : ℕ → Bool) (n : ℕ), T^[k] s n = s (n + k) := fun k s n ↦ by
    induction k generalizing s n with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply]; dsimp only [T]; rw [ih, Nat.add_assoc]
  have htrans : Dynamics.IsTopologicallyTransitive T := by
    rw [Dynamics.isTopologicallyTransitive_iff]; intro U V hUo ⟨u, hu⟩ hVo ⟨v, hv⟩
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hUo u hu
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (2⁻¹ : ℝ) < 1)
    let y : ℕ → Bool := fun k ↦ if k ≤ N then u k else v (k - (N + 1))
    have hyU : y ∈ U := hb (Metric.mem_ball.mpr ((dist_piBool_le_pow_of_agree
      (s₁ := y) (s₂ := u) (N := N) fun k hk ↦ by simp [y, hk]).trans_lt hN))
    have hyV : T^[N + 1] y = v := funext fun k ↦ by
      rw [hT_iter]; simp [y, show ¬(k + (N + 1) ≤ N) by omega]
    exact ⟨N + 1, T^[N + 1] y, ⟨y, hyU, rfl⟩, hyV ▸ hv⟩
  have htuple : (Function.const ℕ false, Function.const ℕ true) ∈ fMeanSensitiveTuples T := by
    rw [mem_fMeanSensitiveTuples_iff, isFMeanSensitiveTuple_iff]
    refine ⟨fun h ↦ Bool.false_ne_true (congrFun h 0), fun ε hε ↦ ?_⟩
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2⁻¹ : ℝ) < 1)
    refine ⟨1 / 2, by norm_num, fun U hUo ⟨u, hu⟩ ↦ ?_⟩
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hUo u hu
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (2⁻¹ : ℝ) < 1)
    let y₁ : ℕ → Bool := fun k ↦ if k ≤ N then u k else false
    let y₂ : ℕ → Bool := fun k ↦ if k ≤ N then u k else true
    have hy₁U : y₁ ∈ U := hb (Metric.mem_ball.mpr ((dist_piBool_le_pow_of_agree
      (s₁ := y₁) (s₂ := u) (N := N) fun k hk ↦ by simp [y₁, hk]).trans_lt hN))
    have hy₂U : y₂ ∈ U := hb (Metric.mem_ball.mpr ((dist_piBool_le_pow_of_agree
      (s₁ := y₂) (s₂ := u) (N := N) fun k hk ↦ by simp [y₂, hk]).trans_lt hN))
    have hhit_ge : ∀ n : ℕ, 8 * (N + 1) ≤ n → 3 / 4 ≤
        (permHitCount T n (Metric.ball (Function.const ℕ false) ε)
          (Metric.ball (Function.const ℕ true) ε) y₁ y₂ : ℝ) / (n : ℝ) := fun n hn ↦ by
      rw [permHitCount_eq_sub]
      have hcount (b : Bool) (y : ℕ → Bool) (hy : ∀ k > N, y k = b) : n - N ≤
          (@Finset.filter (Fin n)
            (fun i ↦ T^[i.1 + 1] y ∈ Metric.ball (Function.const ℕ b) ε)
            (Classical.decPred _) Finset.univ).card := by
        have hsub : (Finset.Ico N n).attach.map ⟨fun k ↦ ⟨k.1, (Finset.mem_Ico.mp k.2).2⟩,
              fun a b h ↦ Subtype.ext (congrArg Fin.val h)⟩ ⊆
            @Finset.filter (Fin n)
              (fun i ↦ T^[i.1 + 1] y ∈ Metric.ball (Function.const ℕ b) ε)
              (Classical.decPred _) Finset.univ := fun i hi ↦ by
          simp only [Finset.mem_map, Finset.mem_attach, Subtype.exists, Finset.mem_Ico,
            Finset.mem_filter, Finset.mem_univ, true_and, Metric.mem_ball] at hi ⊢
          obtain ⟨m, ⟨hmN, hmn⟩, him⟩ := hi
          have hiN : N ≤ i.1 := by rw [← him]; exact hmN
          exact (dist_piBool_le_pow_of_agree (s₁ := T^[i.1 + 1] y) (s₂ := Function.const ℕ b)
            (N := M) fun k _ ↦ by rw [hT_iter]; exact hy _ (by omega)).trans_lt hM
        refine le_trans ?_ (Finset.card_le_card hsub)
        simp [Nat.card_Ico]
      let c₁ := (@Finset.filter (Fin n)
        (fun i ↦ T^[i.1 + 1] y₁ ∈ Metric.ball (Function.const ℕ false) ε)
        (Classical.decPred _) Finset.univ).card
      let c₂ := (@Finset.filter (Fin n)
        (fun j ↦ T^[j.1 + 1] y₂ ∈ Metric.ball (Function.const ℕ true) ε)
        (Classical.decPred _) Finset.univ).card
      have h1 : n - N ≤ c₁ := hcount false y₁ fun k hk ↦ by simp [y₁, show ¬(k ≤ N) by omega]
      have h2 : n - N ≤ c₂ := hcount true y₂ fun k hk ↦ by simp [y₂, show ¬(k ≤ N) by omega]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      change 3 / 4 ≤ ((c₁ + c₂ - n : ℕ) : ℝ) / (n : ℝ)
      rw [le_div_iff₀ hn_pos]
      have hsub_ge : n - 2 * N ≤ c₁ + c₂ - n := by omega
      have hcast : ((n - 2 * N : ℕ) : ℝ) ≤ ((c₁ + c₂ - n : ℕ) : ℝ) := by exact_mod_cast hsub_ge
      have hcast2 : (n : ℝ) - 2 * (N : ℝ) ≤ ((n - 2 * N : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
      have hn_real : 8 * ((N : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hbd := isBoundedUnder_div_nat
      (fun n ↦ permHitCount T n (Metric.ball (Function.const ℕ false) ε)
        (Metric.ball (Function.const ℕ true) ε) y₁ y₂)
      (fun n ↦ permHitCount_le_n T n _ _ y₁ y₂)
    refine ⟨y₁, hy₁U, y₂, hy₂U, (by norm_num : (1 / 2 : ℝ) < 3 / 4).trans_le
      (le_limsup_of_frequently_le (Eventually.frequently (eventually_atTop.mpr ⟨8 * (N + 1),
        hhit_ge⟩)) hbd)⟩
  have hMS_ne : (fMeanSensitiveTuples T).Nonempty := ⟨_, htuple⟩
  have hSMS := isStrongMeanSensitive_of_nonempty_fMeanSensitiveTuples hMS_ne
  have hSM_mem := fMeanSensitiveTuples_subset_fSensitiveInMeanTuples T htuple
  have hWSM_mem := fSensitiveInMeanTuples_subset_weaklyFSensitiveInMeanTuples T hSM_mem
  have hDS_sens : IsDensityFSensitive T := by
    obtain ⟨η, hη, hU⟩ := isStrongMeanSensitive_iff_limsup_permExceedCount.mp hSMS
    refine isDensityFSensitive_iff.mpr ⟨η, hη, fun U hUo hUne ↦ ?_⟩
    obtain ⟨x₁, hx₁, x₂, hx₂, hlim⟩ := hU U hUo hUne
    exact ⟨x₁, hx₁, x₂, hx₂, hη.trans hlim⟩
  have hDS_mem : (Function.const ℕ false, Function.const ℕ true) ∈ densityFSensitiveTuples T := by
    rw [mem_densityFSensitiveTuples_iff, isDensityFSensitiveTuple_iff]
    rw [mem_fMeanSensitiveTuples_iff, isFMeanSensitiveTuple_iff] at htuple
    refine ⟨htuple.1, fun ε hε U hUo hUne ↦ ?_⟩
    obtain ⟨c, hc, hU⟩ := htuple.2 ε hε
    obtain ⟨y₁, hy₁, y₂, hy₂, hlim⟩ := hU U hUo hUne
    exact ⟨y₁, hy₁, y₂, hy₂, hc.trans hlim⟩
  exact ⟨htrans, hSMS, hSMS.isStrongSensitiveInMean,
    isWeaklyFSensitiveInMean_of_nonempty_weaklyFSensitiveInMeanTuples ⟨_, hWSM_mem⟩,
    hDS_sens, htuple, hMS_ne, ⟨_, hSM_mem⟩, ⟨_, hWSM_mem⟩, ⟨_, hDS_mem⟩⟩

end Benchmarks

end Papers.arxiv_2401_09741
