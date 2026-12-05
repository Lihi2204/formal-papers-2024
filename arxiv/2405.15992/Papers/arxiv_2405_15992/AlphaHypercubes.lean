module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikola B. Kovachki, Samuel Lanthaler,
   Hrushikesh Mhaskar, "Data Complexity Estimates for Operator Learning", arXiv:2405.15992 (v1),
   https://arxiv.org/abs/2405.15992. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Topology.MetricSpace.Bounded
public import Papers.arxiv_2405_15992.CubePartition
public import Papers.arxiv_2405_15992.FourierModes
public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Classical

/-!
# $\alpha$-Hypercubes in Smooth and Sobolev Function-Space Unit Balls (`arXiv:2405.15992v1`)

This module formalizes Proposition 2.8 (`prop:alpha-cubes`, `paper.tex` lines 304–308 and
1282–1355) together with a finite-regularity bridge relating multi-index partial derivatives
`multiPartialDeriv` to `iteratedFDeriv` on `EuclideanSpace ℝ (Fin d)`:

* **Finite-regularity derivative bridge**: `wordMultiIndex` and
  `iteratedFDeriv_basis_eq_multiPartialDeriv`, identifying `iteratedFDeriv ℝ ℓ f w` evaluated on
  coordinate basis vectors with `multiPartialDeriv (wordMultiIndex j) f w` for any `ContDiff ℝ k f`
  (`ℓ ≤ k`).
* **Domain carriers**: `ckDomainUnitBall`, `domainWkpMultiUnitBall`, and `domainWkpMultiUnitBallLp`
  on nonempty bounded open (and Lipschitz) domains $D \subset \mathbb{R}^d$.
* **Proposition 2.8 (Case II, $C^s(D)$)**: `prop_alpha_cubes_ck` and
  `prop_alpha_cubes_ck_isLipschitzDomain`, proving that $\mathcal{U}(C^s(\overline{D})) \subset
  C(\overline{D})$ contains $\alpha$-hypercubes with decay rate $\alpha = s / d$ using rescaled
  anisotropic plateau bumps `shiftedCubeBump`.
* **Proposition 2.8 (Case I, $W^{s,p}(D)$)**: `prop_alpha_cubes_wkp`,
  `prop_alpha_cubes_wkp_tauCeti`, and `prop_alpha_cubes_wkp_isLipschitzDomain`, proving that
  $\mathcal{U}(W^{s,p}(D)) \subset L^p(D)$ ($1 \le s$, $1 \le p < \infty$) contains
  $\alpha$-hypercubes with decay rate $\alpha = s / d + 1$ using orthonormal trigonometric modes on
  an inscribed subcube.

## Main declarations

* `Papers.«arxiv-2405.15992».wordMultiIndex`,
  `Papers.«arxiv-2405.15992».multiIndexLen_wordMultiIndex`,
  `Papers.«arxiv-2405.15992».iteratedFDeriv_basis_eq_multiPartialDeriv`
* `Papers.«arxiv-2405.15992».ckDomainUnitBall`,
  `Papers.«arxiv-2405.15992».domainWkpMultiUnitBall`,
  `Papers.«arxiv-2405.15992».domainWkpMultiUnitBallLp`
* `Papers.«arxiv-2405.15992».prop_alpha_cubes_ck`,
  `Papers.«arxiv-2405.15992».prop_alpha_cubes_ck_isLipschitzDomain`
* `Papers.«arxiv-2405.15992».prop_alpha_cubes_wkp`,
  `Papers.«arxiv-2405.15992».prop_alpha_cubes_wkp_tauCeti`,
  `Papers.«arxiv-2405.15992».prop_alpha_cubes_wkp_isLipschitzDomain`

## Source correspondence

* `paper.tex` (`arXiv:2405.15992v1`):
  - Section 2.3 (lines 304–308): Proposition 2.8 (`prop:alpha-cubes`).
  - Appendix D (lines 1282–1355): Proof of Proposition 2.8 (Cases I and II).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_15992

open MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal NNReal ContDiff Topology Pointwise

/-! ### Finite-Regularity Multi-Index to `iteratedFDeriv` Bridge -/

/-- Multi-index counting occurrences of each coordinate direction in a word `j : Fin ℓ → Fin d`. -/
def wordMultiIndex {d ℓ : ℕ} (j : Fin ℓ → Fin d) : Fin d → ℕ :=
  fun i ↦ (Finset.univ.filter fun s : Fin ℓ ↦ j s = i).card

theorem wordMultiIndex_def {d ℓ : ℕ} (j : Fin ℓ → Fin d) (i : Fin d) :
    wordMultiIndex j i = (Finset.univ.filter fun s : Fin ℓ ↦ j s = i).card := by rfl

theorem multiIndexLen_wordMultiIndex {d ℓ : ℕ} (j : Fin ℓ → Fin d) :
    multiIndexLen (wordMultiIndex j) = ℓ := by
  rw [multiIndexLen_def]
  simp_rw [wordMultiIndex_def, Finset.card_filter]
  rw [Finset.sum_comm]
  simp

private lemma coordIteratedDeriv_one_eq_fderiv_diff {d : ℕ} (i : Fin d)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hg : DifferentiableAt ℝ g x) :
    coordIteratedDeriv i 1 g x = fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ)) := by
  rw [coordIteratedDeriv_def, iteratedDeriv_one]
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ x + (t - x i) • EuclideanSpace.single i 1
  have hfun : (fun t : ℝ ↦ g (WithLp.toLp 2 (Function.update x.ofLp i t))) = g ∘ γ := by
    ext t
    congr 1
    ext k
    by_cases hk : k = i
    · subst hk
      change Function.update x.ofLp k t k = x k + (t - x k) * (EuclideanSpace.single k (1 : ℝ)) k
      simp
    · change Function.update x.ofLp i t k = x k + (t - x i) * (EuclideanSpace.single i (1 : ℝ)) k
      simp [hk]
  have hγ0 : γ (x i) = x := by simp [γ]
  have h1 : HasDerivAt (fun t : ℝ ↦ (t - x i) • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i 1) (x i) := by
    simpa [one_smul] using ((hasDerivAt_id (x i)).sub_const (x i)).smul_const
      (EuclideanSpace.single i (1 : ℝ))
  have hγ : HasDerivAt γ (EuclideanSpace.single i 1) (x i) := h1.const_add x
  have hf' : HasFDerivAt g (fderiv ℝ g x) (γ (x i)) := by
    rw [hγ0]
    exact hg.hasFDerivAt
  have hcomp : HasDerivAt (g ∘ γ) (fderiv ℝ g x (EuclideanSpace.single i 1)) (x i) :=
    hf'.comp_hasDerivAt (x i) hγ
  rw [hfun, hcomp.deriv]

private lemma coordIteratedDeriv_succ_fun {d : ℕ} (i : Fin d) (m : ℕ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    coordIteratedDeriv i (m + 1) g = coordIteratedDeriv i 1 (coordIteratedDeriv i m g) := by
  ext x
  have hidem_fun : (fun t : ℝ ↦ coordIteratedDeriv i m g
      (WithLp.toLp 2 (Function.update x.ofLp i t))) =
      iteratedDeriv m (fun s : ℝ ↦ g (WithLp.toLp 2 (Function.update x.ofLp i s))) := by
    ext t
    rw [coordIteratedDeriv_def]
    have hidem : (fun s : ℝ ↦ g (WithLp.toLp 2 (Function.update
        (WithLp.toLp 2 (Function.update x.ofLp i t)).ofLp i s))) =
        fun s : ℝ ↦ g (WithLp.toLp 2 (Function.update x.ofLp i s)) := by
      ext s
      change g (WithLp.toLp 2 (Function.update (Function.update x.ofLp i t) i s)) = _
      rw [Function.update_idem]
    have hself : (WithLp.toLp 2 (Function.update x.ofLp i t)) i = t :=
      Function.update_self i t x.ofLp
    rw [hidem, hself]
  rw [coordIteratedDeriv_def, coordIteratedDeriv_def, iteratedDeriv_one, hidem_fun,
    iteratedDeriv_succ]

private lemma coordIteratedDeriv_eq_iteratedFDerivAlong_replicate {d : ℕ} (i : Fin d) :
    ∀ (m : ℕ) {n : ℕ∞ω} {g : EuclideanSpace ℝ (Fin d) → ℝ},
      ContDiff ℝ n g → (m : ℕ∞ω) ≤ n →
      coordIteratedDeriv i m g =
        TauCeti.iteratedFDerivAlong ℝ (List.replicate m (EuclideanSpace.single i (1 : ℝ))) g
  | 0, _, g, _, _ => funext fun x ↦ by
      simp [TauCeti.iteratedFDerivAlong_nil, coordIteratedDeriv_zero]
  | m + 1, n, g, hg, hm => by
    have hm_le : (m : ℕ∞ω) ≤ n := le_trans (by exact_mod_cast Nat.le_succ m) hm
    have ih := coordIteratedDeriv_eq_iteratedFDerivAlong_replicate i m hg hm_le
    have hcd1 : ContDiff ℝ 1
        (TauCeti.iteratedFDerivAlong ℝ (List.replicate m (EuclideanSpace.single i (1 : ℝ))) g) := by
      refine hg.iteratedFDerivAlong _ ?_
      simpa only [List.length_replicate, Nat.cast_add, Nat.cast_one, add_comm (1 : ℕ∞ω)] using hm
    have hdiff : Differentiable ℝ
        (TauCeti.iteratedFDerivAlong ℝ (List.replicate m (EuclideanSpace.single i (1 : ℝ))) g) :=
      hcd1.differentiable one_ne_zero
    rw [coordIteratedDeriv_succ_fun, ih, List.replicate_succ]
    ext x
    rw [coordIteratedDeriv_one_eq_fderiv_diff i (hdiff x), TauCeti.iteratedFDerivAlong_cons_apply]

private lemma sum_map_finRange {m : ℕ} (f : Fin m → ℕ) :
    ((List.finRange m).map f).sum = ∑ t : Fin m, f t := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map,
      Fin.sum_univ_succ, Function.comp_def, ih]

private lemma foldr_coordIteratedDeriv_eq_iteratedFDerivAlong {d : ℕ} :
    ∀ (m : ℕ) (emb : Fin m → Fin d) (ord : Fin m → ℕ) {n : ℕ∞ω}
      {g : EuclideanSpace ℝ (Fin d) → ℝ},
      ContDiff ℝ n g → ((∑ t : Fin m, ord t : ℕ) : ℕ∞ω) ≤ n →
      Fin.foldr m (fun t h ↦ coordIteratedDeriv (emb t) (ord t) h) g =
        TauCeti.iteratedFDerivAlong ℝ
          ((List.finRange m).flatMap fun t ↦
            List.replicate (ord t) (EuclideanSpace.single (emb t) (1 : ℝ))) g
  | 0, _, _, _, g, _, _ => by simp [Fin.foldr_zero, TauCeti.iteratedFDerivAlong_nil]
  | m + 1, emb, ord, n, g, hg, hsum => by
    rw [Fin.foldr_succ, List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    let ws := (List.finRange m).flatMap fun t ↦
      List.replicate (ord t.succ) (EuclideanSpace.single (emb t.succ) (1 : ℝ))
    have hws_len : ws.length = ∑ t : Fin m, ord t.succ := by
      dsimp [ws]
      rw [List.length_flatMap]
      simp_rw [List.length_replicate]
      exact sum_map_finRange (fun t ↦ ord t.succ)
    have hsum_succ : ((∑ t : Fin m, ord t.succ : ℕ) : ℕ∞ω) ≤ n := by
      refine le_trans ?_ hsum
      exact_mod_cast (by
        rw [Fin.sum_univ_succ]
        exact Nat.le_add_left _ _)
    have ih := foldr_coordIteratedDeriv_eq_iteratedFDerivAlong m (emb ∘ Fin.succ) (ord ∘ Fin.succ)
      hg hsum_succ
    have hcd_ws : ContDiff ℝ (ord 0) (TauCeti.iteratedFDerivAlong ℝ ws g) := by
      refine hg.iteratedFDerivAlong ws ?_
      rw [hws_len, ← Nat.cast_add]
      refine le_trans ?_ hsum
      exact_mod_cast (by rw [Fin.sum_univ_succ])
    have ih' : Fin.foldr m (fun t h ↦ coordIteratedDeriv (emb t.succ) (ord t.succ) h) g =
        TauCeti.iteratedFDerivAlong ℝ ws g := by
      simpa [ws, Function.comp_def] using ih
    rw [ih', coordIteratedDeriv_eq_iteratedFDerivAlong_replicate (emb 0) (ord 0) hcd_ws le_rfl,
      ← TauCeti.iteratedFDerivAlong_append]

private lemma count_list_ofFn_eq {d ℓ : ℕ} (j : Fin ℓ → Fin d) (a : Fin d) :
    (List.ofFn j).count a = wordMultiIndex j a := by
  rw [wordMultiIndex_def, Finset.card_filter]
  have hsum : (List.ofFn j).count a = ∑ s : Fin ℓ, if j s = a then 1 else 0 := by
    induction ℓ with
    | zero => simp
    | succ m ih =>
      rw [List.ofFn_succ, List.count_cons, ih (fun s ↦ j s.succ), Fin.sum_univ_succ]
      simp [beq_iff_eq]
      ring
  exact hsum

private lemma count_flatMap_replicate_finRange {d : ℕ} (ν : Fin d → ℕ) (a : Fin d) :
    ((List.finRange d).flatMap fun i ↦ List.replicate (ν i) i).count a = ν a := by
  have hgen : ∀ (l : List (Fin d)), l.Nodup →
      (l.flatMap fun i ↦ List.replicate (ν i) i).count a = if a ∈ l then ν a else 0 := by
    intro l hl
    induction l with
    | nil => simp
    | cons x xs ih =>
      have hnd := List.nodup_cons.mp hl
      rw [List.flatMap_cons, List.count_append, ih hnd.2, List.count_replicate]
      by_cases hxa : x = a
      · subst hxa
        simp [hnd.1]
      · have hax : a ≠ x := Ne.symm hxa
        have hne : (x == a) = false := beq_false_of_ne hxa
        simp [hne, hax]
  simpa using hgen (List.finRange d) (List.nodup_finRange d)

/-- Exact identification of `iteratedFDeriv ℝ ℓ f w` evaluated on coordinate basis vectors with
`multiPartialDeriv (wordMultiIndex j) f w` for any `ContDiff ℝ k f` (`ℓ ≤ k`). -/
theorem iteratedFDeriv_basis_eq_multiPartialDeriv {d k ℓ : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ k f) (hℓ : ℓ ≤ k) (j : Fin ℓ → Fin d) (w : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ ℓ f w (fun s : Fin ℓ ↦ EuclideanSpace.single (j s) (1 : ℝ)) =
      multiPartialDeriv (wordMultiIndex j) f w := by
  have hfℓ : ContDiff ℝ ℓ f := hf.of_le (by exact_mod_cast hℓ)
  have hLHS : iteratedFDeriv ℝ ℓ f w (fun s : Fin ℓ ↦ EuclideanSpace.single (j s) (1 : ℝ)) =
      TauCeti.iteratedFDerivAlong ℝ
        ((List.ofFn j).map fun i : Fin d ↦ EuclideanSpace.single i (1 : ℝ)) f w := by
    rw [← TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hfℓ, List.map_ofFn]
    rfl
  have hperm_idx : (List.ofFn j).Perm ((List.finRange d).flatMap fun i ↦
      List.replicate (wordMultiIndex j i) i) := by
    rw [List.perm_iff_count]
    intro a
    rw [count_list_ofFn_eq, count_flatMap_replicate_finRange]
  have hperm_vec : ((List.ofFn j).map fun i : Fin d ↦ EuclideanSpace.single i (1 : ℝ)).Perm
      ((List.finRange d).flatMap fun i ↦
        List.replicate (wordMultiIndex j i) (EuclideanSpace.single i (1 : ℝ))) := by
    simpa [Function.comp_def, List.map_flatMap, List.map_replicate] using
      hperm_idx.map (fun i : Fin d ↦ EuclideanSpace.single i (1 : ℝ))
  have hperm_eq := hperm_vec.iteratedFDerivAlong_eq hfℓ (by simp)
  have hRHS : multiPartialDeriv (wordMultiIndex j) f =
      TauCeti.iteratedFDerivAlong ℝ
        ((List.finRange d).flatMap fun i ↦
          List.replicate (wordMultiIndex j i) (EuclideanSpace.single i (1 : ℝ))) f := by
    rw [multiPartialDeriv_def]
    refine foldr_coordIteratedDeriv_eq_iteratedFDerivAlong d id (wordMultiIndex j) hfℓ ?_
    have hlen : ∑ t : Fin d, wordMultiIndex j t = ℓ := by
      simpa [multiIndexLen_def] using multiIndexLen_wordMultiIndex j
    simp [hlen]
  rw [hLHS, hperm_eq, ← hRHS]

/-! ### Inscribed Cubes and Function-Space Domain Balls -/

/-- Every nonempty open set `D` in `EuclideanSpace ℝ (Fin d)` (`1 ≤ d`) contains a closed cube
`{x | ∀ i, x i ∈ Set.Icc (a i) (a i + r)}` of positive side length `r > 0`. -/
theorem exists_inscribed_cube_of_isOpen {d : ℕ} (hd : 1 ≤ d)
    (D : Opens (EuclideanSpace ℝ (Fin d))) (hD : (D : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    ∃ (a : Fin d → ℝ) (r : ℝ), 0 < r ∧
      {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Icc (a i) (a i + r)} ⊆
        (D : Set (EuclideanSpace ℝ (Fin d))) := by
  obtain ⟨x₀, hx₀⟩ := hD
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp D.isOpen x₀ hx₀
  refine ⟨fun i ↦ x₀ i, δ / (2 * (d : ℝ)), by positivity, fun x hx ↦ hball ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
  simp_rw [PiLp.sub_apply]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsq : ∑ i : Fin d, ‖x i - x₀ i‖ ^ 2 ≤ (d : ℝ) * (δ / (2 * (d : ℝ))) ^ 2 := by
    calc ∑ i : Fin d, ‖x i - x₀ i‖ ^ 2
      _ ≤ ∑ _i : Fin d, (δ / (2 * (d : ℝ))) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hxi := hx i
          rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxi.1)]
          exact pow_le_pow_left₀ (sub_nonneg.mpr hxi.1) (by linarith [hxi.2]) 2
      _ = (d : ℝ) * (δ / (2 * (d : ℝ))) ^ 2 := by simp
  have hle_half : √(∑ i : Fin d, ‖x i - x₀ i‖ ^ 2) ≤ δ / 2 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    refine hsq.trans ?_
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hcalc : (d : ℝ) * (δ / (2 * (d : ℝ))) ^ 2 = (δ / 2) ^ 2 / (d : ℝ) := by
      field_simp [hd_pos.ne']
    rw [hcalc]
    exact div_le_self (by positivity) hd1
  linarith

/-- Unit ball $\mathcal{U}(C^s(K)) \subset C(K, \mathbb{R})$ on a subset
$K \subset \mathbb{R}^d$. -/
def ckDomainUnitBall {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) (s : ℕ) : Set C(K, ℝ) :=
  {g | ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
    ContDiff ℝ s f ∧ (∀ x : K, g x = f x.1) ∧
    ∀ ν ∈ multiIndexFinset d s, ∀ x ∈ K, |multiPartialDeriv ν f x| ≤ 1}

theorem mem_ckDomainUnitBall_iff {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} {s : ℕ}
    {g : C(K, ℝ)} :
    g ∈ ckDomainUnitBall K s ↔
      ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ s f ∧ (∀ x : K, g x = f x.1) ∧
        ∀ ν ∈ multiIndexFinset d s, ∀ x ∈ K, |multiPartialDeriv ν f x| ≤ 1 := by rfl

/-- Adams–Fournier multi-index Sobolev unit ball $\mathcal{U}(W^{s,p}(D))$ inside
`TauCeti.Wkp volume D p s` on an open domain `D : Opens (EuclideanSpace ℝ (Fin d))`. -/
def domainWkpMultiUnitBall {d : ℕ} (D : Opens (EuclideanSpace ℝ (Fin d))) (s : ℕ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : Set (TauCeti.Wkp volume D p s) :=
  {u | ∃ W : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ,
    (∀ ν ∈ multiIndexFinset d s,
      MemLp (W ν) p (volume.restrict (D : Set (EuclideanSpace ℝ (Fin d))))) ∧
    HasWeakMultiDeriv s (D : Set (EuclideanSpace ℝ (Fin d))) (TauCeti.Wkp.value s u) W ∧
    multiDerivSobolevENorm (volume.restrict (D : Set (EuclideanSpace ℝ (Fin d)))) p d s W ≤ 1}

theorem mem_domainWkpMultiUnitBall_iff {d : ℕ} {D : Opens (EuclideanSpace ℝ (Fin d))}
    {s : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : TauCeti.Wkp volume D p s} :
    u ∈ domainWkpMultiUnitBall D s p ↔
      ∃ W : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ,
        (∀ ν ∈ multiIndexFinset d s,
          MemLp (W ν) p (volume.restrict (D : Set (EuclideanSpace ℝ (Fin d))))) ∧
        HasWeakMultiDeriv s (D : Set (EuclideanSpace ℝ (Fin d))) (TauCeti.Wkp.value s u) W ∧
        multiDerivSobolevENorm
          (volume.restrict (D : Set (EuclideanSpace ℝ (Fin d)))) p d s W ≤ 1 := by rfl

/-- Image of `domainWkpMultiUnitBall D s p` inside `Lp ℝ p (volume.restrict D)`. -/
def domainWkpMultiUnitBallLp {d : ℕ} (D : Opens (EuclideanSpace ℝ (Fin d))) (s : ℕ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : Set (Lp ℝ p (volume.restrict (D : Set (EuclideanSpace ℝ (Fin d))))) :=
  TauCeti.Wkp.value s '' domainWkpMultiUnitBall D s p

theorem mem_domainWkpMultiUnitBallLp_iff {d : ℕ} {D : Opens (EuclideanSpace ℝ (Fin d))}
    {s : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {h : Lp ℝ p (volume.restrict (D : Set (EuclideanSpace ℝ (Fin d))))} :
    h ∈ domainWkpMultiUnitBallLp D s p ↔
      ∃ u ∈ domainWkpMultiUnitBall D s p, TauCeti.Wkp.value s u = h := by rfl

/-! ### Proposition 2.8, Case II: $\alpha$-Hypercubes in $\mathcal{U}(C^s(\overline{D}))$ -/

private lemma length_flatMap_replicate_finRange {d : ℕ} (ν : Fin d → ℕ) :
    ((List.finRange d).flatMap fun i ↦ List.replicate (ν i) i).length = multiIndexLen ν := by
  rw [List.length_flatMap]
  simp_rw [List.length_replicate]
  rw [multiIndexLen_def]
  exact sum_map_finRange ν

private lemma multiPartialDeriv_comp_inv_affine {d : ℕ} (a : Fin d → ℝ) (r : ℝ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (ν : Fin d → ℕ) (hg : ContDiff ℝ (multiIndexLen ν) g)
    (x : EuclideanSpace ℝ (Fin d)) :
    multiPartialDeriv ν (fun y ↦ g (WithLp.toLp 2 fun i ↦ r⁻¹ * (y i - a i))) x =
      (∏ i : Fin d, (r⁻¹) ^ (ν i)) *
        multiPartialDeriv ν g (WithLp.toLp 2 fun i ↦ r⁻¹ * (x i - a i)) := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    r⁻¹ • ContinuousLinearMap.id ℝ _
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ WithLp.toLp 2 fun i ↦ r⁻¹ * (y i - a i)
  let c₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ r⁻¹ * a i
  have hφ_eq : φ = fun y ↦ L y - c₀ := by
    ext y i
    change r⁻¹ * (y i - a i) = r⁻¹ * y i - r⁻¹ * a i
    ring
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := by
    rw [hφ_eq]
    exact L.contDiff.sub contDiff_const
  have hφ : ∀ z : EuclideanSpace ℝ (Fin d), HasFDerivAt φ L z := fun z ↦ by
    rw [hφ_eq]
    exact L.hasFDerivAt.sub_const c₀
  let ws : List (Fin d) := (List.finRange d).flatMap fun i ↦ List.replicate (ν i) i
  have hws_len : ws.length = multiIndexLen ν := length_flatMap_replicate_finRange ν
  let j : Fin ws.length → Fin d := fun s ↦ ws[s]
  have hofFn : List.ofFn j = ws := by
    simp [j]
  have hj_eq : wordMultiIndex j = ν := by
    funext i
    rw [← count_list_ofFn_eq j i, hofFn]
    exact count_flatMap_replicate_finRange ν i
  have hgφ : ContDiff ℝ ws.length (g ∘ φ) := by
    rw [hws_len]
    exact hg.comp (hφ_cd.of_le (by simp))
  have hg_len : ContDiff ℝ ws.length g := hws_len ▸ hg
  have hLHS : multiPartialDeriv ν (fun y ↦ g (φ y)) x =
      iteratedFDeriv ℝ ws.length (g ∘ φ) x (fun s ↦ EuclideanSpace.single (j s) (1 : ℝ)) := by
    rw [← hj_eq]
    exact (iteratedFDeriv_basis_eq_multiPartialDeriv hgφ le_rfl j x).symm
  have hRHS : multiPartialDeriv ν g (φ x) =
      iteratedFDeriv ℝ ws.length g (φ x) (fun s ↦ EuclideanSpace.single (j s) (1 : ℝ)) := by
    rw [← hj_eq]
    exact (iteratedFDeriv_basis_eq_multiPartialDeriv hg_len le_rfl j (φ x)).symm
  rw [hLHS, hRHS]
  have h1 : iteratedFDeriv ℝ ws.length (g ∘ φ) x (fun s ↦ EuclideanSpace.single (j s) (1 : ℝ)) =
      TauCeti.iteratedFDerivAlong ℝ
        (List.ofFn fun s ↦ EuclideanSpace.single (j s) (1 : ℝ)) (g ∘ φ) x := by
    exact (TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv
      (by simpa using hgφ) _ x).symm
  have h2 : TauCeti.iteratedFDerivAlong ℝ
        (List.ofFn fun s ↦ EuclideanSpace.single (j s) (1 : ℝ)) (g ∘ φ) x =
      TauCeti.iteratedFDerivAlong ℝ
        ((List.ofFn fun s ↦ EuclideanSpace.single (j s) (1 : ℝ)).map L) g (φ x) :=
    TauCeti.iteratedFDerivAlong_comp_of_hasFDerivAt hφ (by simpa using hg_len) _
      (by simp) x
  have h3 : TauCeti.iteratedFDerivAlong ℝ
        ((List.ofFn fun s ↦ EuclideanSpace.single (j s) (1 : ℝ)).map L) g (φ x) =
      iteratedFDeriv ℝ ws.length g (φ x) (fun s ↦ r⁻¹ • EuclideanSpace.single (j s) (1 : ℝ)) := by
    rw [List.map_ofFn]
    exact TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv (by simpa using hg_len) _ (φ x)
  rw [h1, h2, h3, ContinuousMultilinearMap.map_smul_univ]
  simp only [Finset.prod_const, Finset.card_fin, smul_eq_mul, hws_len,
    ← Finset.prod_pow_eq_pow_sum, multiIndexLen_def]

/-- For any nonempty bounded open domain $D \subset \mathbb{R}^d$ ($d \ge 1$) and any
$s \ge 1$, the smooth unit ball $\mathcal{U}(C^s(\overline{D})) \subset C(\overline{D})$ contains
$\alpha$-hypercubes of arbitrary dimension with decay rate $\alpha = s / d$. -/
theorem prop_alpha_cubes_ck {d s : ℕ} (hd : 1 ≤ d) (hs : 1 ≤ s)
    (D : Opens (EuclideanSpace ℝ (Fin d)))
    (hD_ne : (D : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hD_bdd : Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin d)))) :
    let K_D : Set (EuclideanSpace ℝ (Fin d)) := closure (D : Set (EuclideanSpace ℝ (Fin d)))
    let _inst : CompactSpace K_D :=
      isCompact_iff_compactSpace.mp
        (Metric.isCompact_of_isClosed_isBounded isClosed_closure hD_bdd.closure)
    ContainsAlphaHypercubes (ckDomainUnitBall K_D s) ((s : ℝ) / (d : ℝ)) := by
  intro K_D _inst
  obtain ⟨a, r, hr_pos, hcube⟩ := exists_inscribed_cube_of_isOpen hd D hD_ne
  let α : ℝ := (s : ℝ) / (d : ℝ)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hα_pos : 0 < α := div_pos hs_pos hd_pos
  let c₀ : ℝ := max 1 r⁻¹
  have hc₀_ge : 1 ≤ c₀ := le_max_left _ _
  have hc_denom_pos : 0 < c₀ ^ s * cubeBumpConst s * (4 : ℝ) ^ s := by
    have := cubeBumpConst_pos s
    positivity
  let c : ℝ := (c₀ ^ s * cubeBumpConst s * (4 : ℝ) ^ s)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hc_denom_pos
  rw [containsAlphaHypercubes_iff]
  refine ⟨hα_pos, 1, zero_lt_one, c, hc_pos, fun n hn ↦ ?_⟩
  let γ : ℝ := (1 / 2 : ℝ)
  have hγ0 : 0 < γ := by norm_num
  have hγ1 : γ < 1 := by norm_num
  let M : ℕ := cubeCellCount hd n
  have hn_le_M : n ≤ M := le_cubeCellCount hd (N := n)
  let emb : Fin n → Fin M := fun j ↦ ⟨j.1, lt_of_lt_of_le j.2 hn_le_M⟩
  let φ_raw : Fin n → EuclideanSpace ℝ (Fin d) → ℝ := fun j x ↦
    shiftedCubeBump hd γ (emb j) (WithLp.toLp 2 fun i ↦ r⁻¹ * (x i - a i))
  have hφ_cd : ∀ j : Fin n, ContDiff ℝ (⊤ : ℕ∞) (φ_raw j) := by
    intro j
    let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      r⁻¹ • ContinuousLinearMap.id ℝ _
    let cvec : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ r⁻¹ * a i
    have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 fun i ↦ r⁻¹ * (x i - a i)) =
        fun x ↦ L x - cvec := by
      ext x i
      change r⁻¹ * (x i - a i) = r⁻¹ * x i - r⁻¹ * a i
      ring
    exact (contDiff_shiftedCubeBump hd γ (emb j)).comp (heq ▸ L.contDiff.sub contDiff_const)
  let φ : Fin n → C(K_D, ℝ) := fun j ↦
    ⟨fun x ↦ φ_raw j x.1, (hφ_cd j).continuous.comp continuous_subtype_val⟩
  let center : Fin n → EuclideanSpace ℝ (Fin d) := fun j ↦
    WithLp.toLp 2 fun i ↦
      a i + r * ((((cubeCellCoords hd (emb j) i : ℕ) : ℝ) + (1 / 2 : ℝ)) /
        (cubeGridSide hd n i : ℝ))
  have hcenter_plat : ∀ j : Fin n,
      (WithLp.toLp 2 fun i ↦ r⁻¹ * (center j i - a i)) ∈ plateauSubBox hd γ (emb j) := by
    intro j
    rw [mem_plateauSubBox_iff]
    intro i
    change r⁻¹ * (a i + r * ((((cubeCellCoords hd (emb j) i : ℕ) : ℝ) + (1 / 2 : ℝ)) /
      (cubeGridSide hd n i : ℝ)) - a i) ∈ Set.Icc _ _
    have hs_pos' : (0 : ℝ) < cubeGridSide hd n i :=
      Nat.cast_pos.mpr (one_le_cubeGridSide hd hn i)
    rw [show r⁻¹ * (a i + r * ((((cubeCellCoords hd (emb j) i : ℕ) : ℝ) + (1 / 2 : ℝ)) /
        (cubeGridSide hd n i : ℝ)) - a i) =
      (((cubeCellCoords hd (emb j) i : ℕ) : ℝ) + (1 / 2 : ℝ)) /
        (cubeGridSide hd n i : ℝ) by field_simp [hr_pos.ne', hs_pos'.ne']; ring]
    constructor <;> exact div_le_div_of_nonneg_right (by norm_num [γ]) hs_pos'.le
  have hcenter_K : ∀ j : Fin n, center j ∈ K_D := by
    intro j
    refine subset_closure (hcube fun i ↦ ?_)
    have hmem_open :=
      openSubBox_subset_unitOpenCube hd hn (emb j)
        (plateauSubBox_subset_openSubBox hd hn hγ1 (emb j) (hcenter_plat j))
    have hi := mem_unitOpenCube.mp hmem_open i
    have hcoord : (WithLp.toLp 2 fun k ↦ r⁻¹ * (center j k - a k)) i =
        (((cubeCellCoords hd (emb j) i : ℕ) : ℝ) + (1 / 2 : ℝ)) /
          (cubeGridSide hd n i : ℝ) := by
      change r⁻¹ * (a i + r * _ - a i) = _
      rw [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul]
    rw [hcoord] at hi
    have hci : center j i = a i + r *
        ((((cubeCellCoords hd (emb j) i : ℕ) : ℝ) + (1 / 2 : ℝ)) /
          (cubeGridSide hd n i : ℝ)) := rfl
    rw [Set.mem_Icc, hci]
    constructor <;> nlinarith [hi.1, hi.2, hr_pos]
  let φStar : Fin n → StrongDual ℝ C(K_D, ℝ) := fun j ↦
    LinearMap.mkContinuous
      { toFun := fun g ↦ g ⟨center j, hcenter_K j⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1
      fun g ↦ by
        rw [one_mul]
        simpa [Real.norm_eq_abs] using g.norm_coe_le_norm ⟨center j, hcenter_K j⟩
  refine ⟨φ, φStar, ?_, ?_⟩
  · rw [isBoundedBiorthogonalSystem_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro j
      refine (ContinuousMap.norm_le (f := φ j) zero_le_one).mpr fun x ↦ ?_
      change |φ_raw j x.1| ≤ 1
      rw [abs_of_nonneg (shiftedCubeBump_nonneg hd γ (emb j) _)]
      exact shiftedCubeBump_le_one hd γ (emb j) _
    · intro j k
      change φ_raw j (center k) = if k = j then 1 else 0
      by_cases hkj : k = j
      · subst hkj
        simp only [↓reduceIte]
        exact shiftedCubeBump_eq_one_of_mem_plateauSubBox hd hn hγ1 (emb k) (hcenter_plat k)
      · simp only [hkj, ↓reduceIte]
        have hdisj : Disjoint (openSubBox hd (emb k)) (openSubBox hd (emb j)) :=
          pairwise_disjoint_openSubBox hd hn fun h ↦ hkj (Fin.ext (Fin.mk.inj h))
        have hk_in := plateauSubBox_subset_openSubBox hd hn hγ1 (emb k) (hcenter_plat k)
        exact shiftedCubeBump_eq_zero_of_notMem hd hn hγ1 (emb j)
          (Set.disjoint_left.mp hdisj hk_in)
    · intro j
      exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  · intro y hy
    rw [mem_ckDomainUnitBall_iff]
    let β : Fin M → ℝ := fun m ↦
      if hm : m.1 < n then (c * (n : ℝ) ^ (-α)) * y ⟨m.1, hm⟩ else 0
    let A : ℝ := c * (n : ℝ) ^ (-α)
    have hA0 : 0 ≤ A := by positivity
    have hβ_bd : ∀ m : Fin M, |β m| ≤ A := fun m ↦ by
      by_cases hm : m.1 < n
      · simp only [β, hm, ↓reduceDIte]
        have hyi := hy ⟨m.1, hm⟩
        rw [abs_mul, abs_of_nonneg hA0, abs_of_nonneg hyi.1]
        exact mul_le_of_le_one_right hA0 hyi.2
      · simp [β, hm, hA0]
    let g_cube : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
      ∑ m : Fin M, β m * shiftedCubeBump hd γ m z
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
      g_cube (WithLp.toLp 2 fun i ↦ r⁻¹ * (x i - a i))
    have hg_cube_cd : ContDiff ℝ (⊤ : ℕ∞) g_cube :=
      ContDiff.sum fun m _ ↦ contDiff_const.mul (contDiff_shiftedCubeBump hd γ m)
    have hf_cd : ContDiff ℝ s f := by
      have heq : f = fun x ↦ ∑ j : Fin n, ((c * (n : ℝ) ^ (-α)) * y j) * φ_raw j x := by
        ext x
        change ∑ m : Fin M, β m * shiftedCubeBump hd γ m
            (WithLp.toLp 2 fun i ↦ r⁻¹ * (x i - a i)) = _
        have hsplit : ∑ m : Fin M, β m * shiftedCubeBump hd γ m
              (WithLp.toLp 2 fun i ↦ r⁻¹ * (x i - a i)) =
            ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ m.1 < n),
              β m * shiftedCubeBump hd γ m (WithLp.toLp 2 fun i ↦ r⁻¹ * (x i - a i)) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          split_ifs with hm
          · rfl
          · simp [β, hm]
        rw [hsplit]
        refine Finset.sum_nbij' (fun m : Fin M ↦ if hm : m.1 < n then ⟨m.1, hm⟩ else ⟨0, hn⟩)
          emb ?_ ?_ ?_ ?_ ?_
        · intro m _
          exact Finset.mem_univ _
        · intro j _
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
        · intro m hm
          have hm' : m.1 < n := (Finset.mem_filter.mp hm).2
          simp only [hm', ↓reduceDIte]
          exact Fin.ext rfl
        · intro j _
          simp only [emb, j.2, ↓reduceDIte]
        · intro m hm
          have hm' : m.1 < n := (Finset.mem_filter.mp hm).2
          simp [β, hm', φ_raw, emb]
      rw [heq]
      exact (ContDiff.sum fun j _ ↦ contDiff_const.mul (hφ_cd j)).of_le (by simp)
    refine ⟨f, hf_cd, ?_, ?_⟩
    · intro x
      simp only [ContinuousMap.coe_smul, ContinuousMap.coe_sum, Pi.smul_apply, Finset.sum_apply,
        smul_eq_mul]
      rw [Finset.mul_sum]
      have hsplit : ∑ m : Fin M, β m * shiftedCubeBump hd γ m
            (WithLp.toLp 2 fun i ↦ r⁻¹ * (x.1 i - a i)) =
          ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ m.1 < n),
            β m * shiftedCubeBump hd γ m (WithLp.toLp 2 fun i ↦ r⁻¹ * (x.1 i - a i)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        split_ifs with hm
        · rfl
        · simp [β, hm]
      change _ = ∑ m : Fin M, β m * shiftedCubeBump hd γ m
        (WithLp.toLp 2 fun i ↦ r⁻¹ * (x.1 i - a i))
      rw [hsplit]
      refine (Finset.sum_nbij' (fun m : Fin M ↦ if hm : m.1 < n then ⟨m.1, hm⟩ else ⟨0, hn⟩)
        emb ?_ ?_ ?_ ?_ ?_).symm
      · intro m _
        exact Finset.mem_univ _
      · intro j _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
      · intro m hm
        have hm' : m.1 < n := (Finset.mem_filter.mp hm).2
        simp only [hm', ↓reduceDIte]
        exact Fin.ext rfl
      · intro j _
        simp only [emb, j.2, ↓reduceDIte]
      · intro m hm
        have hm' : m.1 < n := (Finset.mem_filter.mp hm).2
        simp [β, hm', φ_raw, emb, φ, α, mul_assoc]
    · intro ν hν x _
      have hν_len : multiIndexLen ν ≤ s := mem_multiIndexFinset_iff.mp hν
      have hg_nu : ContDiff ℝ (multiIndexLen ν) g_cube := hg_cube_cd.of_le (by simp)
      rw [multiPartialDeriv_comp_inv_affine a r ν hg_nu x, abs_mul]
      have hscale : |∏ i : Fin d, (r⁻¹) ^ (ν i)| ≤ c₀ ^ s := by
        rw [Finset.abs_prod]
        calc
          ∏ i : Fin d, |(r⁻¹) ^ (ν i)|
            = ∏ i : Fin d, (r⁻¹) ^ (ν i) := by
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              rw [abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hr_pos.le) _)]
          _ = (r⁻¹) ^ (multiIndexLen ν) := by
              rw [Finset.prod_pow_eq_pow_sum, multiIndexLen_def]
          _ ≤ c₀ ^ (multiIndexLen ν) :=
              pow_le_pow_left₀ (inv_nonneg.mpr hr_pos.le) (le_max_right 1 r⁻¹) _
          _ ≤ c₀ ^ s := pow_le_pow_right₀ hc₀_ge hν_len
      have hbump := abs_multiPartialDeriv_sum_shiftedCubeBump_le hd hn hγ0 hγ1 hA0 hβ_bd hν
        (WithLp.toLp 2 fun i ↦ r⁻¹ * (x i - a i))
      have hpow_eq : (2 * (n : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ s / (1 - γ) ^ s =
          (4 : ℝ) ^ s * (n : ℝ) ^ α := by
        have h1m : 1 - γ = (2 : ℝ)⁻¹ := by norm_num [γ]
        have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have hnpow : ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ s = (n : ℝ) ^ α := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ))) s,
            ← Real.rpow_mul hn_nn]
          congr 1
          dsimp [α]
          ring
        rw [h1m, div_eq_mul_inv, inv_pow, inv_inv, mul_pow, hnpow, mul_comm ((2 : ℝ) ^ s) _,
          mul_assoc, ← mul_pow, show (2 : ℝ) * 2 = 4 by norm_num, mul_comm ((n : ℝ) ^ α)]
      rw [mul_div_assoc] at hbump
      rw [hpow_eq] at hbump
      have hprod_cancel : A * (cubeBumpConst s * ((4 : ℝ) ^ s * (n : ℝ) ^ α)) =
          c * (cubeBumpConst s * (4 : ℝ) ^ s) := by
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        calc
          c * (n : ℝ) ^ (-α) * (cubeBumpConst s * ((4 : ℝ) ^ s * (n : ℝ) ^ α))
            = c * (cubeBumpConst s * (4 : ℝ) ^ s) * ((n : ℝ) ^ (-α) * (n : ℝ) ^ α) := by ring
          _ = c * (cubeBumpConst s * (4 : ℝ) ^ s) * 1 := by
              rw [← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero]
          _ = c * (cubeBumpConst s * (4 : ℝ) ^ s) := mul_one _
      rw [hprod_cancel] at hbump
      calc
        |∏ i : Fin d, (r⁻¹) ^ (ν i)| *
            |multiPartialDeriv ν g_cube (WithLp.toLp 2 fun i ↦ r⁻¹ * (x i - a i))|
          ≤ c₀ ^ s * (c * (cubeBumpConst s * (4 : ℝ) ^ s)) :=
              mul_le_mul hscale hbump (abs_nonneg _) (pow_nonneg (zero_le_one.trans hc₀_ge) _)
        _ = (c₀ ^ s * cubeBumpConst s * (4 : ℝ) ^ s) * c := by ring
        _ = 1 := mul_inv_cancel₀ hc_denom_pos.ne'

/-- Specialization of `prop_alpha_cubes_ck` to any nonempty bounded Lipschitz domain
`Ω ⊂ ℝ^d`, showing $\mathcal{U}(C^s(\overline{\Omega}))$ contains $\alpha$-hypercubes with decay
rate $\alpha = s / d$. -/
theorem prop_alpha_cubes_ck_isLipschitzDomain {d s : ℕ} (hd : 1 ≤ d) (hs : 1 ≤ s)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hLip : Ω.IsLipschitzDomain E)
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω) :
    let K_Ω : Set (EuclideanSpace ℝ (Fin d)) := closure Ω
    let _inst : CompactSpace K_Ω :=
      isCompact_iff_compactSpace.mp
        (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure)
    ContainsAlphaHypercubes (ckDomainUnitBall K_Ω s) ((s : ℝ) / (d : ℝ)) :=
  prop_alpha_cubes_ck hd hs ⟨Ω, hLip.isOpen⟩ hΩ_ne hΩ_bdd

/-! ### Proposition 2.8, Case I: $\alpha$-Hypercubes in $\mathcal{U}(W^{s,p}(D))$ -/

private lemma contDiff_trigBasis1D_nonneg {k : ℤ} (hk : 0 ≤ k) :
    ContDiff ℝ (⊤ : ℕ∞) (trigBasis1D k) := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [trigBasis1D_zero]
    exact contDiff_const
  · have hkpos : 0 < k := lt_of_le_of_ne hk (Ne.symm hk0)
    rw [show trigBasis1D k = fun t ↦ Real.sqrt 2 * Real.cos (2 * Real.pi * (k : ℝ) * t)
      from funext (trigBasis1D_pos hkpos)]
    exact contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))

private lemma abs_iteratedDeriv_trigBasis1D_affine_le {k : ℤ} (hk : 0 ≤ k) {m : ℕ}
    (hkm : k ≤ (m : ℤ)) {r : ℝ} (hr : 0 < r) (a : ℝ) (ℓ : ℕ) (t : ℝ) :
    |iteratedDeriv ℓ (fun u : ℝ ↦ trigBasis1D k (r⁻¹ * (u - a))) t| ≤
      Real.sqrt 2 * (max 1 (2 * Real.pi * (m : ℝ) * r⁻¹)) ^ ℓ := by
  let B : ℝ := max 1 (2 * Real.pi * (m : ℝ) * r⁻¹)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hsqrt : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  by_cases hk0 : k = 0
  · subst hk0
    have hfun : (fun u : ℝ ↦ trigBasis1D 0 (r⁻¹ * (u - a))) = fun _ ↦ (1 : ℝ) := by
      ext u
      rw [trigBasis1D_zero]
    rw [hfun]
    cases ℓ with
    | zero =>
      simp [hsqrt]
    | succ ℓ' =>
      rw [iteratedDeriv_const]
      simp
  · have hkpos : 0 < k := lt_of_le_of_ne hk (Ne.symm hk0)
    have hfun : (fun u : ℝ ↦ trigBasis1D k (r⁻¹ * (u - a))) =
        fun u ↦ Real.sqrt 2 * Real.cos ((2 * Real.pi * (k : ℝ) * r⁻¹) * u +
          (-(2 * Real.pi * (k : ℝ) * r⁻¹ * a))) := by
      ext u
      rw [trigBasis1D_pos hkpos]
      ring_nf
    rw [hfun, iteratedDeriv_const_mul_field]
    let freq : ℝ := 2 * Real.pi * (k : ℝ) * r⁻¹
    let phase : ℝ := -(2 * Real.pi * (k : ℝ) * r⁻¹ * a)
    have hder : iteratedDeriv ℓ (fun u ↦ Real.cos (freq * u + phase)) t =
        freq ^ ℓ * iteratedDeriv ℓ Real.cos (freq * t + phase) := by
      have h1 : iteratedDeriv ℓ (fun u ↦ Real.cos (freq * u + phase)) t =
          freq ^ ℓ * iteratedDeriv ℓ (fun z ↦ Real.cos (z + phase)) (freq * t) := by
        simpa [smul_eq_mul] using
          congrFun (TauCeti.iteratedDeriv_comp_mul_left ℓ freq (fun z ↦ Real.cos (z + phase))) t
      rw [h1, iteratedDeriv_comp_add_const]
    rw [hder, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    have hfreq_nn : 0 ≤ freq := by
      have hk_nn : (0 : ℝ) ≤ k := by exact_mod_cast hk
      have hpi : 0 ≤ Real.pi := Real.pi_pos.le
      positivity
    rw [abs_of_nonneg (pow_nonneg hfreq_nn ℓ)]
    have hfreq_le : freq ≤ B := by
      have hkm_real : (k : ℝ) ≤ m := by exact_mod_cast hkm
      have hle : freq ≤ 2 * Real.pi * (m : ℝ) * r⁻¹ := by
        dsimp [freq]
        gcongr
      exact hle.trans (le_max_right _ _)
    calc
      Real.sqrt 2 * (freq ^ ℓ * |iteratedDeriv ℓ Real.cos (freq * t + phase)|)
        ≤ Real.sqrt 2 * (B ^ ℓ * 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg 2)
            exact mul_le_mul (pow_le_pow_left₀ hfreq_nn hfreq_le ℓ)
              (Real.abs_iteratedDeriv_cos_le_one ℓ (freq * t + phase)) (abs_nonneg _)
              (pow_nonneg (zero_le_one.trans hB1) _)
      _ = Real.sqrt 2 * B ^ ℓ := by rw [mul_one]

private lemma setIntegral_inscribed_box_trig {d : ℕ} {a : Fin d → ℝ} {r : ℝ} (hr : 0 < r)
    (k k' : Fin d → ℤ) :
    ∫ x in {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Ioo (a i) (a i + r)},
        trigMode k (WithLp.toLp 2 fun i ↦ r⁻¹ * (x i - a i)) *
          trigMode k' (WithLp.toLp 2 fun i ↦ r⁻¹ * (x i - a i)) =
      r ^ d * (if k = k' then 1 else 0) := by
  let Q₀ : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | ∀ i : Fin d, x i ∈ Set.Ioo (a i) (a i + r)}
  let va : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 a
  let e_add : EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
    (Homeomorph.addLeft va).toMeasurableEquiv
  have hmp_add : MeasurePreserving e_add volume volume :=
    ⟨(Homeomorph.addLeft va).continuous.measurable,
      Measure.IsAddLeftInvariant.map_add_left_eq_self va⟩
  have hpre : e_add ⁻¹' Q₀ = r • (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))) := by
    ext y
    simp only [Set.mem_preimage, e_add, Homeomorph.toMeasurableEquiv_coe,
      Homeomorph.coe_addLeft, Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne', SetLike.mem_coe,
      mem_unitOpenCube, Set.mem_ofPred_eq, Q₀]
    refine forall_congr' fun i ↦ ?_
    change (a i < a i + y i ∧ a i + y i < a i + r) ↔ (0 < r⁻¹ * y i ∧ r⁻¹ * y i < 1)
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨mul_pos (inv_pos.mpr hr) (by linarith), by
        rw [inv_mul_lt_iff₀ hr]; linarith⟩
    · rintro ⟨h1, h2⟩
      rw [inv_mul_lt_iff₀ hr, mul_one] at h2
      have hy0 : 0 < y i := pos_of_mul_pos_right h1 (inv_nonneg.mpr hr.le)
      exact ⟨by linarith, by linarith⟩
  let F : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ trigMode k z * trigMode k' z
  have h1 : (∫ x in Q₀, F (WithLp.toLp 2 fun i ↦ r⁻¹ * (x i - a i))) =
      ∫ y in r • (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))), F (r⁻¹ • y) := by
    rw [← hmp_add.setIntegral_preimage_emb e_add.measurableEmbedding
        (fun x ↦ F (WithLp.toLp 2 fun i ↦ r⁻¹ * (x i - a i))) Q₀, hpre]
    refine setIntegral_congr_fun ((unitOpenCube d).isOpen.smul₀ hr.ne').measurableSet fun y _ ↦ ?_
    have heq : (WithLp.toLp 2 fun i ↦ r⁻¹ * (e_add y i - a i)) = r⁻¹ • y := by
      ext i
      change r⁻¹ * (a i + y i - a i) = r⁻¹ * y i
      ring
    rw [heq]
  have h2 : ∫ z in (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))), F z =
      (r ^ d)⁻¹ * ∫ y in r • (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))), F (r⁻¹ • y) := by
    have hs := Measure.setIntegral_comp_smul_of_pos
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (fun y ↦ F (r⁻¹ • y)) (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))) hr
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
    have hcomp : (fun z : EuclideanSpace ℝ (Fin d) ↦ F (r⁻¹ • (r • z))) = F := by
      ext z
      rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    rw [hfin, hcomp, smul_eq_mul] at hs
    exact hs
  have hcube : ∫ z in (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))), F z =
      if k = k' then 1 else 0 := by
    simpa [F, cubeMeasure_def] using integral_trigMode_mul k k'
  rw [h1]
  have hpow_ne : r ^ d ≠ 0 := pow_ne_zero d hr.ne'
  calc
    ∫ y in r • (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))), F (r⁻¹ • y)
      = r ^ d * ((r ^ d)⁻¹ *
          ∫ y in r • (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))), F (r⁻¹ • y)) := by
          field_simp [hpow_ne]
    _ = r ^ d * ∫ z in (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))), F z := by rw [← h2]
    _ = r ^ d * (if k = k' then 1 else 0) := by rw [hcube]

private lemma trig_dual_opNorm_le {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) [Fact (1 ≤ p)]
    {D Q₀ : Set (EuclideanSpace ℝ (Fin d))} (hQ₀_sub_D : Q₀ ⊆ D)
    (hvolD_lt : volume D < ⊤) {B₀ M₀ M : ℝ} (hB₀_pos : 0 < B₀) (hM₀_pos : 0 < M₀)
    (hM_bd : M₀ * B₀ * (volume D).toReal ^ (1 - 1 / p.toReal) ≤ M)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ_bd : ∀ x, |ψ x| ≤ B₀)
    (h : Lp ℝ p (volume.restrict D)) :
    M₀ * |∫ x in Q₀, ψ x * h x| ≤ M * ‖h‖ := by
  have : IsFiniteMeasure (volume.restrict D) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hvolD_lt⟩
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
  have hint_h : Integrable (h : EuclideanSpace ℝ (Fin d) → ℝ) (volume.restrict D) :=
    memLp_one_iff_integrable.mp ((Lp.memLp h).mono_exponent hp)
  have hint_D : Integrable (fun x ↦ |h x|) (volume.restrict D) := hint_h.abs
  have h1 : |∫ x in Q₀, ψ x * h x| ≤ B₀ * ∫ x in Q₀, |h x| := by
    calc
      |∫ x in Q₀, ψ x * h x|
        ≤ ∫ x in Q₀, |ψ x * h x| := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun x ↦ ψ x * h x)
      _ ≤ ∫ x in Q₀, B₀ * |h x| := by
            refine integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _)
              ((hint_D.mono_measure (Measure.restrict_mono hQ₀_sub_D le_rfl)).const_mul B₀)
              (.of_forall fun x ↦ ?_)
            dsimp only
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hψ_bd x) (abs_nonneg _)
      _ = B₀ * ∫ x in Q₀, |h x| := integral_const_mul _ _
  have h2 : ∫ x in Q₀, |h x| ≤ ∫ x in D, |h x| :=
    setIntegral_mono_set hint_D (.of_forall fun _ ↦ abs_nonneg _)
      (.of_forall fun _ hx ↦ hQ₀_sub_D hx)
  have h3 : ∫ x in D, |h x| =
      (eLpNorm (h : EuclideanSpace ℝ (Fin d) → ℝ) 1 (volume.restrict D)).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable h)]
    have hof : ENNReal.ofReal (∫ x in D, ‖h x‖) = ∫⁻ x in D, ‖h x‖ₑ :=
      ofReal_integral_norm_eq_lintegral_eNorm hint_h
    have hof2 := congrArg ENNReal.toReal hof
    simp only [Real.norm_eq_abs] at hof2
    rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)] at hof2
  have h4 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp (Lp.aestronglyMeasurable h)
  rw [Measure.restrict_apply_univ, ENNReal.toReal_one, one_div_one] at h4
  have hne_top : eLpNorm (h : EuclideanSpace ℝ (Fin d) → ℝ) p (volume.restrict D) *
      volume D ^ (1 - 1 / p.toReal) ≠ ⊤ := by
    refine ENNReal.mul_ne_top (Lp.eLpNorm_ne_top h) ?_
    exact ENNReal.rpow_ne_top_of_nonneg
      (sub_nonneg.mpr (div_le_one_of_le₀ (by simpa using ENNReal.toReal_mono hp_top hp) hp_pos.le))
      hvolD_lt.ne
  have h4_real := ENNReal.toReal_mono hne_top h4
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← Lp.norm_def] at h4_real
  have h5 : M₀ * (B₀ * ∫ x in D, |h x|) ≤ M * ‖h‖ := by
    rw [h3]
    calc
      M₀ * (B₀ * (eLpNorm (h : EuclideanSpace ℝ (Fin d) → ℝ) 1 (volume.restrict D)).toReal)
        ≤ M₀ * (B₀ * (‖h‖ * (volume D).toReal ^ (1 - 1 / p.toReal))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4_real hB₀_pos.le) hM₀_pos.le
      _ = (M₀ * B₀ * (volume D).toReal ^ (1 - 1 / p.toReal)) * ‖h‖ := by ring
      _ ≤ M * ‖h‖ := mul_le_mul_of_nonneg_right hM_bd (norm_nonneg h)
  exact (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hB₀_pos.le))
    hM₀_pos.le).trans h5

private lemma trig_comb_multiPartialDeriv_le {d s n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {a : Fin d → ℝ} {r : ℝ} (hr_pos : 0 < r) (m : ℕ)
    (hm_le : (m : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
    (modeIdx : Fin n → Fin d → ℤ) (hmode_nn : ∀ j i, 0 ≤ modeIdx j i)
    (hmode_lt : ∀ j i, modeIdx j i ≤ (m : ℤ))
    {α rScale c scale bound : ℝ} (hrScale_pos : 0 < rScale) (hscale0 : 0 ≤ scale)
    (hscale_le : scale ≤ c * (n : ℝ) ^ (-α))
    (hc_prod : c * ((max 1 (4 * Real.pi * r⁻¹)) ^ s * ((Real.sqrt 2) ^ d * rScale)) = bound)
    (hc0 : 0 ≤ c) (hα_eq : α = (s : ℝ) / (d : ℝ) + 1)
    {y : Fin n → ℝ} (hy : ∀ j, y j ∈ Set.Icc (0 : ℝ) 1)
    {ν : Fin d → ℕ} (hν : ν ∈ multiIndexFinset d s) (x : EuclideanSpace ℝ (Fin d)) :
    |multiPartialDeriv ν (fun z ↦ ∑ j : Fin n, (scale * y j) *
      (rScale * trigMode (modeIdx j) (WithLp.toLp 2 fun i ↦ r⁻¹ * (z i - a i)))) x| ≤ bound := by
  have hν_len : multiIndexLen ν ≤ s := mem_multiIndexFinset_iff.mp hν
  have hf_sep : (fun z : EuclideanSpace ℝ (Fin d) ↦ ∑ j : Fin n, (scale * y j) *
      (rScale * trigMode (modeIdx j) (WithLp.toLp 2 fun i ↦ r⁻¹ * (z i - a i)))) =
      fun z : EuclideanSpace ℝ (Fin d) ↦ ∑ j : Fin n, (scale * y j * rScale) *
        ∏ i : Fin d, trigBasis1D (modeIdx j i) (r⁻¹ * (z i - a i)) := by
    ext z
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [trigMode_def]
    change (scale * y j) *
        (rScale * ∏ i : Fin d, trigBasis1D (modeIdx j i) (r⁻¹ * (z i - a i))) =
      scale * y j * rScale * ∏ i : Fin d, trigBasis1D (modeIdx j i) (r⁻¹ * (z i - a i))
    ring
  rw [hf_sep, multiPartialDeriv_sum_sepProd Finset.univ (fun j ↦ scale * y j * rScale)
    (fun j i t ↦ trigBasis1D (modeIdx j i) (r⁻¹ * (t - a i)))
    (fun j _ i ↦ (contDiff_trigBasis1D_nonneg (hmode_nn j i)).comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const)))
    ν x]
  let B : ℝ := max 1 (2 * Real.pi * (m : ℝ) * r⁻¹)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB_le : B ≤ max 1 (4 * Real.pi * r⁻¹) * (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
      Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
    refine max_le (hn1.trans (le_mul_of_one_le_left (by positivity) (le_max_left _ _))) ?_
    calc
      2 * Real.pi * (m : ℝ) * r⁻¹
        ≤ 2 * Real.pi * (2 * (n : ℝ) ^ ((1 : ℝ) / (d : ℝ))) * r⁻¹ := by gcongr
      _ = (4 * Real.pi * r⁻¹) * (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by ring
      _ ≤ max 1 (4 * Real.pi * r⁻¹) * (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
            gcongr; exact le_max_right _ _
  have hterm : ∀ j : Fin n,
      |(scale * y j * rScale) * ∏ i : Fin d, iteratedDeriv (ν i)
          (fun t ↦ trigBasis1D (modeIdx j i) (r⁻¹ * (t - a i))) (x i)| ≤ bound / (n : ℝ) := by
    intro j
    rw [abs_mul, Finset.abs_prod]
    have hprod_le : (∏ i : Fin d, |iteratedDeriv (ν i)
        (fun t ↦ trigBasis1D (modeIdx j i) (r⁻¹ * (t - a i))) (x i)|) ≤
        (Real.sqrt 2) ^ d * B ^ s := by
      calc
        ∏ i : Fin d, |iteratedDeriv (ν i)
            (fun t ↦ trigBasis1D (modeIdx j i) (r⁻¹ * (t - a i))) (x i)|
          ≤ ∏ i : Fin d, (Real.sqrt 2 * B ^ (ν i)) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦
                abs_iteratedDeriv_trigBasis1D_affine_le (hmode_nn j i) (hmode_lt j i)
                  hr_pos (a i) (ν i) (x i)
        _ = (Real.sqrt 2) ^ d * B ^ (multiIndexLen ν) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
                Finset.prod_pow_eq_pow_sum, multiIndexLen_def]
        _ ≤ (Real.sqrt 2) ^ d * B ^ s := by gcongr
    have hBs_le : B ^ s ≤ (max 1 (4 * Real.pi * r⁻¹)) ^ s * (n : ℝ) ^ ((s : ℝ) / (d : ℝ)) := by
      have h1 := pow_le_pow_left₀ (zero_le_one.trans hB1) hB_le s
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ))) s,
        ← Real.rpow_mul (Nat.cast_nonneg n)] at h1
      have hexp : ((1 : ℝ) / (d : ℝ)) * (s : ℝ) = (s : ℝ) / (d : ℝ) := by ring
      rwa [hexp] at h1
    have hscale_bd : |scale * y j * rScale| ≤ c * (n : ℝ) ^ (-α) * rScale := by
      have hyj : |y j| ≤ 1 := by rw [abs_of_nonneg (hy j).1]; exact (hy j).2
      calc
        |scale * y j * rScale| = scale * |y j| * rScale := by
            rw [abs_mul, abs_mul, abs_of_nonneg hscale0, abs_of_pos hrScale_pos]
        _ ≤ scale * 1 * rScale := by gcongr
        _ ≤ c * (n : ℝ) ^ (-α) * rScale := by rw [mul_one]; gcongr
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hpow_cancel : (n : ℝ) ^ (-α) * (n : ℝ) ^ ((s : ℝ) / (d : ℝ)) = (n : ℝ)⁻¹ := by
      rw [← Real.rpow_add hn_pos, hα_eq, show -((s : ℝ) / (d : ℝ) + 1) + (s : ℝ) / (d : ℝ) = -1
        by ring, Real.rpow_neg_one]
    calc
      |scale * y j * rScale| * ∏ i : Fin d, |iteratedDeriv (ν i)
          (fun t ↦ trigBasis1D (modeIdx j i) (r⁻¹ * (t - a i))) (x i)|
        ≤ (c * (n : ℝ) ^ (-α) * rScale) * ((Real.sqrt 2) ^ d *
            ((max 1 (4 * Real.pi * r⁻¹)) ^ s * (n : ℝ) ^ ((s : ℝ) / (d : ℝ)))) :=
            mul_le_mul hscale_bd
              (hprod_le.trans (mul_le_mul_of_nonneg_left hBs_le (by positivity)))
              (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
      _ = (c * ((max 1 (4 * Real.pi * r⁻¹)) ^ s * ((Real.sqrt 2) ^ d * rScale))) *
            ((n : ℝ) ^ (-α) * (n : ℝ) ^ ((s : ℝ) / (d : ℝ))) := by ring
      _ = bound / (n : ℝ) := by rw [hc_prod, hpow_cancel, div_eq_mul_inv]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ j : Fin n, |(scale * y j * rScale) * ∏ i : Fin d, iteratedDeriv (ν i)
        (fun t ↦ trigBasis1D (modeIdx j i) (r⁻¹ * (t - a i))) (x i)|
      ≤ ∑ _j : Fin n, bound / (n : ℝ) := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (n : ℝ) * (bound / (n : ℝ)) := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    _ = bound := by
          have hn_ne : (n : ℝ) ≠ 0 := by positivity
          field_simp [hn_ne]

private lemma trig_comb_sobolev_and_iterated_le {d s : ℕ} (hd : 1 ≤ d)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    (D : Opens (EuclideanSpace ℝ (Fin d)))
    (hvolD_lt : volume (D : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cd : ContDiff ℝ (⊤ : ℕ∞) f)
    {N_card bound : ℝ} (hN_pos : 0 < N_card)
    (hs_le_N : ((s : ℝ) + 1) * (d : ℝ) ^ s ≤ N_card)
    (hbound_eq : bound = (N_card * max 1 ((volume (D : Set (EuclideanSpace ℝ (Fin d)))).toReal ^
      (1 / p.toReal)))⁻¹)
    (hD_fin_bd : ∀ ν ∈ multiIndexFinset d s, ∀ x, |multiPartialDeriv ν f x| ≤ bound) :
    (∃ W : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ ν ∈ multiIndexFinset d s,
        MemLp (W ν) p (volume.restrict (D : Set (EuclideanSpace ℝ (Fin d))))) ∧
      HasWeakMultiDeriv s (D : Set (EuclideanSpace ℝ (Fin d))) f W ∧
      multiDerivSobolevENorm
        (volume.restrict (D : Set (EuclideanSpace ℝ (Fin d)))) p d s W ≤ 1) ∧
    (∀ i ≤ s,
      MemLp (iteratedFDeriv ℝ i f) p
        (volume.restrict (D : Set (EuclideanSpace ℝ (Fin d))))) ∧
    (∑ i ∈ Finset.range (s + 1),
      lpNorm (iteratedFDeriv ℝ i f) p
        (volume.restrict (D : Set (EuclideanSpace ℝ (Fin d)))) ≤ 1) := by
  have : IsFiniteMeasure (volume.restrict (D : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hvolD_lt⟩
  let volD : ℝ := (volume (D : Set (EuclideanSpace ℝ (Fin d)))).toReal
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
  have hbound_nn : 0 ≤ bound := by rw [hbound_eq]; positivity
  let W : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ := fun ν ↦ multiPartialDeriv ν f
  have hW_mem : ∀ ν ∈ multiIndexFinset d s,
      MemLp (W ν) p (volume.restrict (D : Set (EuclideanSpace ℝ (Fin d)))) := fun ν hν ↦
    MemLp.of_bound (contDiff_multiPartialDeriv ν hf_cd).continuous.aestronglyMeasurable bound
      (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hD_fin_bd ν hν x)
  have hW_eLp : ∀ ν ∈ multiIndexFinset d s,
      eLpNorm (W ν) p (volume.restrict (D : Set (EuclideanSpace ℝ (Fin d)))) ≤
        ENNReal.ofReal (bound * volD ^ (1 / p.toReal)) := fun ν hν ↦ by
    have he := eLpNorm_le_of_ae_bound
      (μ := volume.restrict (D : Set (EuclideanSpace ℝ (Fin d)))) (p := p)
      (contDiff_multiPartialDeriv ν hf_cd).continuous.aestronglyMeasurable
      (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hD_fin_bd ν hν x)
    rw [Measure.restrict_apply_univ] at he
    refine he.trans_eq ?_
    have hvol_nn : 0 ≤ volD := ENNReal.toReal_nonneg
    have hrpow_nn : 0 ≤ volD ^ p.toReal⁻¹ := Real.rpow_nonneg hvol_nn _
    rw [← ENNReal.ofReal_toReal hvolD_lt.ne]
    change (ENNReal.ofReal volD) ^ p.toReal⁻¹ * ENNReal.ofReal bound =
      ENNReal.ofReal (bound * volD ^ (1 / p.toReal))
    rw [ENNReal.ofReal_rpow_of_nonneg hvol_nn (inv_nonneg.mpr hp_pos.le),
      ← ENNReal.ofReal_mul hrpow_nn, mul_comm, ← one_div]
  have h_sob_le :
      multiDerivSobolevENorm (volume.restrict (D : Set (EuclideanSpace ℝ (Fin d)))) p d s W ≤
        1 := by
    rw [multiDerivSobolevENorm_def, ite_eq_right hp_top]
    have hcard_le : ((multiIndexFinset d s).card : ℝ) ^ (1 / p.toReal) ≤ N_card := by
      have hc_ge1 : (1 : ℝ) ≤ (multiIndexFinset d s).card := by
        have : (0 : Fin d → ℕ) ∈ multiIndexFinset d s := by simp [mem_multiIndexFinset_iff]
        exact_mod_cast Finset.card_pos.mpr ⟨_, this⟩
      have h1 : ((multiIndexFinset d s).card : ℝ) ^ (1 / p.toReal) ≤
          ((multiIndexFinset d s).card : ℝ) := by
        have hle1 : 1 / p.toReal ≤ 1 :=
          div_le_one_of_le₀ (by simpa using ENNReal.toReal_mono hp_top hp) hp_pos.le
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hc_ge1 hle1
      have h2 : ((multiIndexFinset d s).card : ℝ) ≤ ((s : ℝ) + 1) * (d : ℝ) ^ s := by
        exact_mod_cast card_multiIndexFinset_le hd s
      exact h1.trans (h2.trans hs_le_N)
    have hreal_le : ((multiIndexFinset d s).card : ℝ) ^ (1 / p.toReal) *
        (bound * volD ^ (1 / p.toReal)) ≤ 1 := by
      calc
        ((multiIndexFinset d s).card : ℝ) ^ (1 / p.toReal) * (bound * volD ^ (1 / p.toReal))
          ≤ N_card * (bound * max 1 (volD ^ (1 / p.toReal))) :=
              mul_le_mul hcard_le (mul_le_mul_of_nonneg_left (le_max_right _ _) hbound_nn)
                (by positivity) hN_pos.le
        _ = (N_card * max 1 (volD ^ (1 / p.toReal))) *
              (N_card * max 1 (volD ^ (1 / p.toReal)))⁻¹ := by rw [hbound_eq]; ring
        _ = 1 := mul_inv_cancel₀ (by positivity)
    have hsum_le : ∑ ν ∈ multiIndexFinset d s,
        eLpNorm (W ν) p (volume.restrict (D : Set (EuclideanSpace ℝ (Fin d)))) ^ p.toReal ≤
        ENNReal.ofReal (((multiIndexFinset d s).card : ℝ) *
          (bound * volD ^ (1 / p.toReal)) ^ p.toReal) := by
      calc
        ∑ ν ∈ multiIndexFinset d s,
            eLpNorm (W ν) p (volume.restrict (D : Set (EuclideanSpace ℝ (Fin d)))) ^ p.toReal
          ≤ ∑ _ν ∈ multiIndexFinset d s,
              ENNReal.ofReal (bound * volD ^ (1 / p.toReal)) ^ p.toReal :=
              Finset.sum_le_sum fun ν hν ↦ ENNReal.rpow_le_rpow (hW_eLp ν hν) hp_pos.le
        _ = ENNReal.ofReal (((multiIndexFinset d s).card : ℝ) *
              (bound * volD ^ (1 / p.toReal)) ^ p.toReal) := by
            rw [Finset.sum_const, nsmul_eq_mul,
              ENNReal.ofReal_rpow_of_nonneg (by positivity) hp_pos.le,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have hpow := ENNReal.rpow_le_rpow hsum_le (one_div_nonneg.mpr hp_pos.le)
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hp_pos.le),
      Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hpow
    exact hpow.trans (ENNReal.ofReal_le_one.mpr hreal_le)
  have hiter_bd : ∀ i ≤ s, ∀ x : EuclideanSpace ℝ (Fin d),
      ‖iteratedFDeriv ℝ i f x‖ ≤ (d : ℝ) ^ i * bound := by
    intro i hi x
    refine (TauCeti.norm_iteratedFDeriv_le_sum_coordinateDeriv
      (hf_cd.of_le (by simp) : ContDiff ℝ i f) x).trans ?_
    have hterm : ∀ w : Fin i → Fin d,
        ‖TauCeti.coordinateDeriv (List.ofFn w) f x‖ ≤ bound := fun w ↦ by
      rw [TauCeti.coordinateDeriv_ofFn_eq_iteratedFDeriv w
          (hf_cd.of_le (by simp) : ContDiff ℝ i f) x,
        iteratedFDeriv_basis_eq_multiPartialDeriv
          (hf_cd.of_le (by simp) : ContDiff ℝ s f) hi w x, Real.norm_eq_abs]
      exact hD_fin_bd (wordMultiIndex w)
        (mem_multiIndexFinset_iff.mpr ((multiIndexLen_wordMultiIndex w).symm ▸ hi)) x
    calc
      ∑ w : Fin i → Fin d, ‖TauCeti.coordinateDeriv (List.ofFn w) f x‖
        ≤ ∑ _w : Fin i → Fin d, bound := Finset.sum_le_sum fun w _ ↦ hterm w
      _ = (d : ℝ) ^ i * bound := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun]
          simp_rw [Fintype.card_fin]
          rw [nsmul_eq_mul, Nat.cast_pow]
  have hiter_mem : ∀ i ≤ s,
      MemLp (iteratedFDeriv ℝ i f) p (volume.restrict (D : Set (EuclideanSpace ℝ (Fin d)))) :=
    fun i hi ↦ by
      have hf_i : ContDiff ℝ i f := hf_cd.of_le (by simp)
      exact MemLp.of_bound
        (hf_i.continuous_iteratedFDeriv le_rfl).aestronglyMeasurable
        ((d : ℝ) ^ i * bound) (.of_forall fun x ↦ hiter_bd i hi x)
  have hiter_sum : ∑ i ∈ Finset.range (s + 1),
      lpNorm (iteratedFDeriv ℝ i f) p
        (volume.restrict (D : Set (EuclideanSpace ℝ (Fin d)))) ≤ 1 := by
    have hterm : ∀ i ∈ Finset.range (s + 1),
        lpNorm (iteratedFDeriv ℝ i f) p
          (volume.restrict (D : Set (EuclideanSpace ℝ (Fin d)))) ≤
            (d : ℝ) ^ s * (bound * volD ^ (1 / p.toReal)) := by
      intro i hi
      have his : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hf_i : ContDiff ℝ i f := hf_cd.of_le (by simp)
      have he := eLpNorm_le_of_ae_bound
        (μ := volume.restrict (D : Set (EuclideanSpace ℝ (Fin d)))) (p := p)
        (hf_i.continuous_iteratedFDeriv le_rfl).aestronglyMeasurable
        (.of_forall fun x ↦ hiter_bd i his x)
      rw [Measure.restrict_apply_univ, ← one_div, mul_comm] at he
      have hne_top : ENNReal.ofReal ((d : ℝ) ^ i * bound) *
          volume (D : Set (EuclideanSpace ℝ (Fin d))) ^ (1 / p.toReal) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg
          (one_div_nonneg.mpr hp_pos.le) hvolD_lt.ne)
      have hto := ENNReal.toReal_mono hne_top he
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← ENNReal.toReal_rpow] at hto
      change lpNorm (iteratedFDeriv ℝ i f) p
          (volume.restrict (D : Set (EuclideanSpace ℝ (Fin d)))) ≤
        (d : ℝ) ^ i * bound * volD ^ (1 / p.toReal) at hto
      have hdi : (d : ℝ) ^ i ≤ (d : ℝ) ^ s := pow_le_pow_right₀ (by exact_mod_cast hd) his
      calc
        lpNorm (iteratedFDeriv ℝ i f) p
            (volume.restrict (D : Set (EuclideanSpace ℝ (Fin d))))
          ≤ (d : ℝ) ^ i * bound * volD ^ (1 / p.toReal) := hto
        _ ≤ (d : ℝ) ^ s * (bound * volD ^ (1 / p.toReal)) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hdi (by positivity)
    calc
      ∑ i ∈ Finset.range (s + 1),
          lpNorm (iteratedFDeriv ℝ i f) p
            (volume.restrict (D : Set (EuclideanSpace ℝ (Fin d))))
        ≤ ∑ _i ∈ Finset.range (s + 1), (d : ℝ) ^ s * (bound * volD ^ (1 / p.toReal)) :=
            Finset.sum_le_sum hterm
      _ = ((s : ℝ) + 1) * (d : ℝ) ^ s * (bound * volD ^ (1 / p.toReal)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ N_card * (bound * max 1 (volD ^ (1 / p.toReal))) :=
            mul_le_mul hs_le_N
              (mul_le_mul_of_nonneg_left (le_max_right _ _) hbound_nn) (by positivity) hN_pos.le
      _ = 1 := by
            rw [hbound_eq]
            dsimp [volD]
            have hne : N_card * max 1
                ((volume (D : Set (EuclideanSpace ℝ (Fin d)))).toReal ^ (1 / p.toReal)) ≠ 0 := by
              positivity
            field_simp [hne]
  exact ⟨⟨W, hW_mem, hasWeakMultiDeriv_of_contDiff s D.isOpen.measurableSet hf_cd, h_sob_le⟩,
    hiter_mem, hiter_sum⟩

private lemma alpha_cubes_wkp_common {d s : ℕ} (hd : 1 ≤ d) (hs : 1 ≤ s)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (hp_top : p ≠ ⊤) [Fact (1 ≤ p)]
    (D : Opens (EuclideanSpace ℝ (Fin d)))
    (hD_ne : (D : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hD_bdd : Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin d)))) :
    let α : ℝ := (s : ℝ) / (d : ℝ) + 1
    ∃ M > 0, ∃ c > 0, ∀ n : ℕ, 1 ≤ n →
      ∃ (φ : Fin n → Lp ℝ p (volume.restrict (D : Set (EuclideanSpace ℝ (Fin d)))))
        (φStar : Fin n →
          StrongDual ℝ (Lp ℝ p (volume.restrict (D : Set (EuclideanSpace ℝ (Fin d)))))),
        IsBoundedBiorthogonalSystem M φ φStar ∧
        ∀ y : Fin n → ℝ, (∀ j : Fin n, y j ∈ Set.Icc (0 : ℝ) 1) →
          ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
            ContDiff ℝ (⊤ : ℕ∞) f ∧
            ((c * (n : ℝ) ^ (-α)) • (∑ j : Fin n, y j • φ j) :
                Lp ℝ p (volume.restrict (D : Set (EuclideanSpace ℝ (Fin d)))))
              =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin d)))] f ∧
            (∃ W : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ,
              (∀ ν ∈ multiIndexFinset d s,
                MemLp (W ν) p (volume.restrict (D : Set (EuclideanSpace ℝ (Fin d))))) ∧
              HasWeakMultiDeriv s (D : Set (EuclideanSpace ℝ (Fin d))) f W ∧
              multiDerivSobolevENorm
                (volume.restrict (D : Set (EuclideanSpace ℝ (Fin d)))) p d s W ≤ 1) ∧
            (∀ i ≤ s,
              MemLp (iteratedFDeriv ℝ i f) p
                (volume.restrict (D : Set (EuclideanSpace ℝ (Fin d))))) ∧
            (∑ i ∈ Finset.range (s + 1),
              lpNorm (iteratedFDeriv ℝ i f) p
                (volume.restrict (D : Set (EuclideanSpace ℝ (Fin d)))) ≤ 1) := by
  intro α
  obtain ⟨a, r, hr_pos, hcube⟩ := exists_inscribed_cube_of_isOpen hd D hD_ne
  let Q₀ : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | ∀ i : Fin d, x i ∈ Set.Ioo (a i) (a i + r)}
  have hQ₀_sub_D : Q₀ ⊆ (D : Set (EuclideanSpace ℝ (Fin d))) := fun x hx ↦
    hcube fun i ↦ ⟨(hx i).1.le, (hx i).2.le⟩
  have hvolD_lt : volume (D : Set (EuclideanSpace ℝ (Fin d))) < ⊤ := hD_bdd.measure_lt_top
  have : IsFiniteMeasure (volume.restrict (D : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hvolD_lt⟩
  have : IsFiniteMeasure (volume.restrict Q₀) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono hQ₀_sub_D).trans_lt hvolD_lt⟩
  let volD : ℝ := (volume (D : Set (EuclideanSpace ℝ (Fin d)))).toReal
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
  let rScale : ℝ := r ^ (-(d : ℝ) / 2)
  have hrScale_pos : 0 < rScale := Real.rpow_pos_of_pos hr_pos _
  let B₀ : ℝ := (Real.sqrt 2) ^ d * rScale
  have hB₀_pos : 0 < B₀ := by positivity
  let M₀ : ℝ := max 1 (B₀ * volD ^ (1 / p.toReal))
  have hM₀_ge : 1 ≤ M₀ := le_max_left _ _
  have hM₀_pos : 0 < M₀ := zero_lt_one.trans_le hM₀_ge
  let M : ℝ := max 1 (M₀ * B₀ * volD ^ (1 - 1 / p.toReal))
  have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  let K_deriv : ℝ := (max 1 (4 * Real.pi * r⁻¹)) ^ s * B₀
  have hK_deriv_pos : 0 < K_deriv := by positivity
  let N_card : ℝ := ((s : ℝ) + 1) * (d : ℝ) ^ s
  have hN_card_pos : 0 < N_card := by
    have : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    positivity
  let c : ℝ := (N_card * max 1 (volD ^ (1 / p.toReal)) * K_deriv)⁻¹
  have hc_pos : 0 < c := by positivity
  refine ⟨M, hM_pos, c, hc_pos, fun n hn ↦ ?_⟩
  let m : ℕ := cubeGridBase d n + 1
  have hn_lt_md : n < m ^ d := lt_pow_cubeGridBase_succ hd
  have hm_le : (m : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
    have hpow : ((cubeGridBase d n : ℝ)) ^ d ≤ (n : ℝ) := by
      exact_mod_cast pow_cubeGridBase_le (d := d) hn
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have h1 : (cubeGridBase d n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
      have h0 := Real.rpow_le_rpow (by positivity) hpow (by positivity : (0 : ℝ) ≤ 1 / d)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
        mul_one_div_cancel hd_pos.ne', Real.rpow_one] at h0
    have h2 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
      Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
    have : (m : ℝ) = (cubeGridBase d n : ℝ) + 1 := by simp [m]
    linarith
  let e_mode : (Fin d → Fin m) ≃ Fin (m ^ d) :=
    (Fintype.equivFin (Fin d → Fin m)).trans (finCongr (by simp))
  let modeIdx : Fin n → (Fin d → ℤ) := fun j i ↦
    ((e_mode.symm ⟨j.1, lt_trans j.2 hn_lt_md⟩ i : ℕ) : ℤ)
  have hmode_inj : Function.Injective modeIdx := by
    intro j₁ j₂ h
    have h1 : e_mode.symm ⟨j₁.1, lt_trans j₁.2 hn_lt_md⟩ =
        e_mode.symm ⟨j₂.1, lt_trans j₂.2 hn_lt_md⟩ := by
      ext i
      exact Int.ofNat.inj (congrFun h i)
    exact Fin.ext (Fin.mk.inj (e_mode.symm.injective h1))
  have hmode_nn : ∀ j : Fin n, ∀ i : Fin d, 0 ≤ modeIdx j i := fun _ _ ↦ Int.natCast_nonneg _
  have hmode_lt : ∀ j : Fin n, ∀ i : Fin d, modeIdx j i ≤ (m : ℤ) := fun j i ↦
    le_of_lt (Int.ofNat_lt.mpr (e_mode.symm ⟨j.1, lt_trans j.2 hn_lt_md⟩ i).2)
  let ψ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ := fun j x ↦
    rScale * trigMode (modeIdx j) (WithLp.toLp 2 fun i ↦ r⁻¹ * (x i - a i))
  have hψ_bd : ∀ j : Fin n, ∀ x : EuclideanSpace ℝ (Fin d), |ψ j x| ≤ B₀ := fun j x ↦ by
    rw [abs_mul, abs_of_pos hrScale_pos]
    exact (mul_le_mul_of_nonneg_left (abs_trigMode_le _ _) hrScale_pos.le).trans_eq (mul_comm _ _)
  have hψ_cd : ∀ j : Fin n, ContDiff ℝ (⊤ : ℕ∞) (ψ j) := fun j ↦ by
    have heq : ψ j = fun x ↦ rScale * ∏ i : Fin d,
        trigBasis1D (modeIdx j i) (r⁻¹ * (x i - a i)) := rfl
    rw [heq]
    refine contDiff_const.mul (contDiff_prod fun i _ ↦ ?_)
    exact (contDiff_trigBasis1D_nonneg (hmode_nn j i)).comp
      (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.sub contDiff_const))
  have hψ_mem : ∀ j : Fin n,
      MemLp (ψ j) p (volume.restrict (D : Set (EuclideanSpace ℝ (Fin d)))) := fun j ↦
    MemLp.of_bound (hψ_cd j).continuous.aestronglyMeasurable B₀
      (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hψ_bd j x)
  let φ : Fin n → Lp ℝ p (volume.restrict (D : Set (EuclideanSpace ℝ (Fin d)))) := fun j ↦
    M₀⁻¹ • (hψ_mem j).toLp (ψ j)
  have hφ_norm : ∀ j : Fin n, ‖φ j‖ ≤ 1 := fun j ↦ by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM₀_pos.le),
      Lp.norm_toLp (ψ j) (hψ_mem j)]
    have he := eLpNorm_le_of_ae_bound
      (μ := volume.restrict (D : Set (EuclideanSpace ℝ (Fin d)))) (p := p)
      (hψ_cd j).continuous.aestronglyMeasurable
      (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hψ_bd j x)
    rw [Measure.restrict_apply_univ, mul_comm, ← one_div] at he
    have hto : (eLpNorm (ψ j) p (volume.restrict (D : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤
        B₀ * volD ^ (1 / p.toReal) := by
      have hne_top :
          ENNReal.ofReal B₀ * (volume (D : Set (EuclideanSpace ℝ (Fin d)))) ^ (1 / p.toReal) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg
          (one_div_nonneg.mpr hp_pos.le) hvolD_lt.ne)
      have hmono := ENNReal.toReal_mono hne_top he
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB₀_pos.le, ← ENNReal.toReal_rpow] at hmono
      exact hmono
    calc
      M₀⁻¹ * (eLpNorm (ψ j) p (volume.restrict (D : Set (EuclideanSpace ℝ (Fin d))))).toReal
        ≤ M₀⁻¹ * (B₀ * volD ^ (1 / p.toReal)) :=
            mul_le_mul_of_nonneg_left hto (inv_nonneg.mpr hM₀_pos.le)
      _ ≤ M₀⁻¹ * M₀ := mul_le_mul_of_nonneg_left (le_max_right _ _) (inv_nonneg.mpr hM₀_pos.le)
      _ = 1 := inv_mul_cancel₀ hM₀_pos.ne'
  have h_int_ψ : ∀ (j : Fin n)
      (h : Lp ℝ p (volume.restrict (D : Set (EuclideanSpace ℝ (Fin d))))),
      Integrable (fun x ↦ ψ j x * h x) (volume.restrict Q₀) := fun j h ↦ by
    have hmem_Q : MemLp (h : EuclideanSpace ℝ (Fin d) → ℝ) p (volume.restrict Q₀) :=
      (Lp.memLp h).mono_measure (Measure.restrict_mono (μ := volume) hQ₀_sub_D le_rfl)
    have hint_Q : Integrable (h : EuclideanSpace ℝ (Fin d) → ℝ) (volume.restrict Q₀) :=
      memLp_one_iff_integrable.mp (hmem_Q.mono_exponent hp)
    exact hint_Q.bdd_mul (hψ_cd j).continuous.aestronglyMeasurable
      (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hψ_bd j x)
  let φStar : Fin n →
      StrongDual ℝ (Lp ℝ p (volume.restrict (D : Set (EuclideanSpace ℝ (Fin d))))) := fun j ↦
    LinearMap.mkContinuous
      { toFun := fun h ↦ M₀ * ∫ x in Q₀, ψ j x * h x
        map_add' := fun h₁ h₂ ↦ by
          have hae : (fun x ↦ ψ j x *
              (h₁ + h₂ : Lp ℝ p (volume.restrict (D : Set (EuclideanSpace ℝ (Fin d))))) x)
              =ᵐ[volume.restrict Q₀] fun x ↦ ψ j x * h₁ x + ψ j x * h₂ x := by
            have hsub := Measure.restrict_mono (μ := volume) hQ₀_sub_D le_rfl
            filter_upwards [ae_mono hsub (Lp.coeFn_add h₁ h₂)] with x hx
            rw [hx, Pi.add_apply, mul_add]
          rw [integral_congr_ae hae, integral_add (h_int_ψ j h₁) (h_int_ψ j h₂), mul_add]
        map_smul' := fun a' h ↦ by
          have hae : (fun x ↦ ψ j x *
              (a' • h : Lp ℝ p (volume.restrict (D : Set (EuclideanSpace ℝ (Fin d))))) x)
              =ᵐ[volume.restrict Q₀] fun x ↦ a' * (ψ j x * h x) := by
            have hsub := Measure.restrict_mono (μ := volume) hQ₀_sub_D le_rfl
            filter_upwards [ae_mono hsub (Lp.coeFn_smul a' h)] with x hx
            rw [hx, Pi.smul_apply, smul_eq_mul]
            ring
          rw [integral_congr_ae hae, integral_const_mul, RingHom.id_apply, smul_eq_mul]
          ring }
      M
      fun h ↦ by
        rw [Real.norm_eq_abs]
        change |M₀ * ∫ x in Q₀, ψ j x * h x| ≤ M * ‖h‖
        rw [abs_mul, abs_of_pos hM₀_pos]
        exact trig_dual_opNorm_le hp hp_top hQ₀_sub_D hvolD_lt hB₀_pos hM₀_pos (le_max_right _ _)
          (hψ_bd j) h
  refine ⟨φ, φStar, ?_, ?_⟩
  · rw [isBoundedBiorthogonalSystem_iff]
    refine ⟨hφ_norm, ?_, fun j ↦ LinearMap.mkContinuous_norm_le _ hM_pos.le _⟩
    intro j k
    change M₀ * ∫ x in Q₀, ψ k x * (φ j : EuclideanSpace ℝ (Fin d) → ℝ) x = if k = j then 1 else 0
    have hae : (fun x ↦ ψ k x * (φ j : EuclideanSpace ℝ (Fin d) → ℝ) x)
        =ᵐ[volume.restrict Q₀] fun x ↦ M₀⁻¹ * (ψ k x * ψ j x) := by
      have hsub := Measure.restrict_mono (μ := volume) hQ₀_sub_D le_rfl
      have hsm := Lp.coeFn_smul M₀⁻¹ ((hψ_mem j).toLp (ψ j))
      have hto := (hψ_mem j).coeFn_toLp
      filter_upwards [ae_mono hsub hsm, ae_mono hsub hto] with x hx1 hx2
      change ψ k x *
        ((M₀⁻¹ • (hψ_mem j).toLp (ψ j) :
          Lp ℝ p (volume.restrict (D : Set (EuclideanSpace ℝ (Fin d))))) x) = _
      rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
      ring
    rw [integral_congr_ae hae, integral_const_mul, ← mul_assoc, mul_inv_cancel₀ hM₀_pos.ne',
      one_mul]
    have hprod_eq : (fun x : EuclideanSpace ℝ (Fin d) ↦ ψ k x * ψ j x) =
        fun x ↦ r ^ (-(d : ℝ)) *
          (trigMode (modeIdx k) (WithLp.toLp 2 fun i ↦ r⁻¹ * (x i - a i)) *
            trigMode (modeIdx j) (WithLp.toLp 2 fun i ↦ r⁻¹ * (x i - a i))) := by
      ext x
      dsimp [ψ, rScale]
      have hr2 : r ^ (-(d : ℝ) / 2) * r ^ (-(d : ℝ) / 2) = r ^ (-(d : ℝ)) := by
        rw [← Real.rpow_add hr_pos]; congr 1; ring
      calc
        r ^ (-(d : ℝ) / 2) * trigMode (modeIdx k) _ * (r ^ (-(d : ℝ) / 2) * trigMode (modeIdx j) _)
          = (r ^ (-(d : ℝ) / 2) * r ^ (-(d : ℝ) / 2)) *
              (trigMode (modeIdx k) _ * trigMode (modeIdx j) _) := by ring
        _ = _ := by rw [hr2]
    rw [hprod_eq, integral_const_mul, setIntegral_inscribed_box_trig hr_pos (modeIdx k) (modeIdx j),
      ← mul_assoc]
    have hcancel : r ^ (-(d : ℝ)) * r ^ d = 1 := by
      rw [← Real.rpow_natCast r d, ← Real.rpow_add hr_pos, neg_add_cancel, Real.rpow_zero]
    simp only [hcancel, one_mul, hmode_inj.eq_iff]
  · intro y hy
    let scale : ℝ := c * (n : ℝ) ^ (-α) * M₀⁻¹
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
      ∑ j : Fin n, (scale * y j) * ψ j x
    have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f :=
      ContDiff.sum fun j _ ↦ contDiff_const.mul (hψ_cd j)
    have hf_ae : ((c * (n : ℝ) ^ (-α)) • (∑ j : Fin n, y j • φ j) :
          Lp ℝ p (volume.restrict (D : Set (EuclideanSpace ℝ (Fin d)))))
        =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin d)))] f := by
      have h_lin : ((c * (n : ℝ) ^ (-α)) • (∑ j : Fin n, y j • φ j) :
            Lp ℝ p (volume.restrict (D : Set (EuclideanSpace ℝ (Fin d))))) =
          ∑ j : Fin n, (scale * y j) • (hψ_mem j).toLp (ψ j) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [φ, scale]
        rw [smul_smul, smul_smul]
        congr 1; ring
      rw [h_lin]
      have hsum_ae : ∀ (sFin : Finset (Fin n)),
          ((∑ j ∈ sFin, (scale * y j) • (hψ_mem j).toLp (ψ j) :
              Lp ℝ p (volume.restrict (D : Set (EuclideanSpace ℝ (Fin d))))) :
            EuclideanSpace ℝ (Fin d) → ℝ)
          =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin d)))]
          fun x ↦ ∑ j ∈ sFin, (scale * y j) * ψ j x := by
        intro sFin
        induction sFin using Finset.induction_on with
        | empty =>
          simpa [Pi.zero_def] using
            (Lp.coeFn_zero ℝ p (volume.restrict (D : Set (EuclideanSpace ℝ (Fin d)))))
        | @insert j sFin hj ih =>
          conv_lhs => rw [Finset.sum_insert hj]
          conv_rhs => intro x; rw [Finset.sum_insert hj]
          filter_upwards [Lp.coeFn_add ((scale * y j) • (hψ_mem j).toLp (ψ j))
              (∑ k ∈ sFin, (scale * y k) • (hψ_mem k).toLp (ψ k)),
            Lp.coeFn_smul (scale * y j) ((hψ_mem j).toLp (ψ j)),
            (hψ_mem j).coeFn_toLp, ih] with x hadd hsm hto hsum
          rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hto, hsum]
      exact hsum_ae Finset.univ
    let bound : ℝ := (N_card * max 1 (volD ^ (1 / p.toReal)))⁻¹
    have hD_fin_bd : ∀ ν ∈ multiIndexFinset d s, ∀ x : EuclideanSpace ℝ (Fin d),
        |multiPartialDeriv ν f x| ≤ bound := fun ν hν x ↦ by
      have hc_prod : c * ((max 1 (4 * Real.pi * r⁻¹)) ^ s * ((Real.sqrt 2) ^ d * rScale)) =
          bound := by
        dsimp [c, K_deriv, B₀, bound]
        have h1 : N_card * max 1 (volD ^ (1 / p.toReal)) ≠ 0 := by positivity
        have h2 : (max 1 (4 * Real.pi * r⁻¹)) ^ s * ((Real.sqrt 2) ^ d * rScale) ≠ 0 := by
          positivity
        field_simp [h1, h2]
      exact trig_comb_multiPartialDeriv_le hd hn hr_pos m hm_le modeIdx hmode_nn hmode_lt
        hrScale_pos (by positivity)
        (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hM₀_ge))
        hc_prod hc_pos.le rfl hy hν x
    obtain ⟨hW, hiter_mem, hiter_sum⟩ := trig_comb_sobolev_and_iterated_le hd p hp hp_top D hvolD_lt
      hf_cd hN_card_pos le_rfl rfl hD_fin_bd
    exact ⟨f, hf_cd, hf_ae, hW, hiter_mem, hiter_sum⟩

/-- For any nonempty bounded open domain $D \subset \mathbb{R}^d$ ($d \ge 1$), $s \ge 1$, and
$1 \le p < \infty$, the Sobolev unit ball
`domainWkpMultiUnitBallLp D s p ⊆ Lp ℝ p (volume.restrict D)` contains $\alpha$-hypercubes of
arbitrary dimension with decay rate $\alpha = s / d + 1$. -/
theorem prop_alpha_cubes_wkp {d s : ℕ} (hd : 1 ≤ d) (hs : 1 ≤ s)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (hp_top : p ≠ ⊤) [Fact (1 ≤ p)]
    (D : Opens (EuclideanSpace ℝ (Fin d)))
    (hD_ne : (D : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hD_bdd : Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin d)))) :
    ContainsAlphaHypercubes (domainWkpMultiUnitBallLp D s p) ((s : ℝ) / (d : ℝ) + 1) := by
  have hα_pos : 0 < (s : ℝ) / (d : ℝ) + 1 := by
    have : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    positivity
  obtain ⟨M, hM_pos, c, hc_pos, hdata⟩ := alpha_cubes_wkp_common hd hs p hp hp_top D hD_ne hD_bdd
  rw [containsAlphaHypercubes_iff]
  refine ⟨hα_pos, M, hM_pos, c, hc_pos, fun n hn ↦ ?_⟩
  obtain ⟨φ, φStar, hbio, hmem⟩ := hdata n hn
  refine ⟨φ, φStar, hbio, fun y hy ↦ ?_⟩
  obtain ⟨f, hf_cd, hf_ae, ⟨W, hW_mem, hW_weak, hW_norm⟩, hf_mem, _⟩ := hmem y hy
  obtain ⟨u, hu_ae⟩ := TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn s
    (hf_cd.contDiffOn.of_le (by simp)) hf_mem
  have hval_eq : TauCeti.Wkp.value s u = (c * (n : ℝ) ^ (-((s : ℝ) / (d : ℝ) + 1))) •
      ∑ j : Fin n, y j • φ j :=
    Lp.ext (hu_ae.trans hf_ae.symm)
  have hweak_u :
      HasWeakMultiDeriv s (D : Set (EuclideanSpace ℝ (Fin d))) (TauCeti.Wkp.value s u) W := by
    rw [hasWeakMultiDeriv_iff] at hW_weak ⊢
    refine ⟨hW_weak.1.trans hu_ae.symm, fun ν hν ψt hψt hsupp htsupp ↦ ?_⟩
    rw [hW_weak.2 ν hν ψt hψt hsupp htsupp]
    congr 1
    refine setIntegral_congr_ae D.isOpen.measurableSet ?_
    filter_upwards [ae_imp_of_ae_restrict hu_ae] with x hx hxD
    rw [hx hxD]
  exact ⟨u, ⟨W, hW_mem, hweak_u, hW_norm⟩, hval_eq⟩

/-- For any nonempty bounded open domain $D \subset \mathbb{R}^d$ ($d \ge 1$), $s \ge 1$, and
$1 \le p < \infty$, the image `TauCeti.Wkp.value s '' Metric.closedBall 0 1` inside
`Lp ℝ p (volume.restrict D)` contains $\alpha$-hypercubes with decay rate $\alpha = s / d + 1$. -/
theorem prop_alpha_cubes_wkp_tauCeti {d s : ℕ} (hd : 1 ≤ d) (hs : 1 ≤ s)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (hp_top : p ≠ ⊤) [Fact (1 ≤ p)]
    (D : Opens (EuclideanSpace ℝ (Fin d)))
    (hD_ne : (D : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hD_bdd : Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin d)))) :
    ContainsAlphaHypercubes
      (TauCeti.Wkp.value s '' Metric.closedBall (0 : TauCeti.Wkp volume D p s) 1)
      ((s : ℝ) / (d : ℝ) + 1) := by
  have hα_pos : 0 < (s : ℝ) / (d : ℝ) + 1 := by
    have : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    positivity
  obtain ⟨M, hM_pos, c, hc_pos, hdata⟩ := alpha_cubes_wkp_common hd hs p hp hp_top D hD_ne hD_bdd
  rw [containsAlphaHypercubes_iff]
  refine ⟨hα_pos, M, hM_pos, c, hc_pos, fun n hn ↦ ?_⟩
  obtain ⟨φ, φStar, hbio, hmem⟩ := hdata n hn
  refine ⟨φ, φStar, hbio, fun y hy ↦ ?_⟩
  obtain ⟨f, hf_cd, hf_ae, -, hf_mem, hsum_le⟩ := hmem y hy
  obtain ⟨u, hu_ae⟩ := TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn s
    (hf_cd.contDiffOn.of_le (by simp)) hf_mem
  have hu_norm : u ∈ Metric.closedBall (0 : TauCeti.Wkp volume D p s) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (TauCeti.Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn s u
      (hf_cd.contDiffOn.of_le (by simp)) hu_ae).trans hsum_le
  exact ⟨u, hu_norm, Lp.ext (hu_ae.trans hf_ae.symm)⟩

/-- Specialization of `prop_alpha_cubes_wkp` to any nonempty bounded Lipschitz domain `Ω ⊂ ℝ^d`,
showing $\mathcal{U}(W^{s,p}(\Omega))$ contains $\alpha$-hypercubes with decay rate
$\alpha = s / d + 1$. -/
theorem prop_alpha_cubes_wkp_isLipschitzDomain {d s : ℕ} (hd : 1 ≤ d) (hs : 1 ≤ s)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (hp_top : p ≠ ⊤) [Fact (1 ≤ p)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hLip : Ω.IsLipschitzDomain E)
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω) :
    ContainsAlphaHypercubes (domainWkpMultiUnitBallLp ⟨Ω, hLip.isOpen⟩ s p)
      ((s : ℝ) / (d : ℝ) + 1) :=
  prop_alpha_cubes_wkp hd hs p hp hp_top ⟨Ω, hLip.isOpen⟩ hΩ_ne hΩ_bdd

end Papers.arxiv_2405_15992

end

