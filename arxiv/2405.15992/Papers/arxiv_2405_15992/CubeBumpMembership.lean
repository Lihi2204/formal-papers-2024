module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikola B. Kovachki, Samuel Lanthaler,
   Hrushikesh Mhaskar, "Data Complexity Estimates for Operator Learning", arXiv:2405.15992 (v2),
   https://arxiv.org/abs/2405.15992. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Papers.arxiv_2405_15992.CubeSobolevEmbedding
public import TauCeti.Analysis.Sobolev.Wkp.Classical
public import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Cube Unit-Ball Boundedness and Bump-Sum Membership (`arXiv:2405.15992v2`)

This module proves boundedness of cube $C^k$ and $W^{k,q}$ unit balls in $L^p((0, 1)^d)$ and
establishes unit-ball membership for linear combinations of shifted plateau bump functions
`shiftedCubeBump`, supporting Theorem 2.1 and Theorem 2.2 in `CubeWidths.lean`:

* Boundedness of `ckCubeUnitBall`, `ckZeroCubeUnitBall`, `wkpMultiUnitBall`, and `wkpUnitBallLp`
  (both when $p \le q$ and in the Sobolev embedding regime).
* Identification of the `TauCeti.Wkp` iterated-gradient components with multi-index weak partial
  derivatives (`evalGradCLM_iteratedGradient_ae_eq`), yielding the norm bound
  `isBounded_wkpMultiUnitBall`.
* Smooth bump sums `sumCubeBumps` and `sumCubeBumpsCont`, together with explicit sufficient
  conditions for membership in `ckZeroCubeUnitBall`, `ckCubeUnitBall`, and `wkpMultiUnitBall`.

## Main declarations

* `Papers.«arxiv-2405.15992».isBounded_ckCubeUnitBall`,
  `Papers.«arxiv-2405.15992».isBounded_ckZeroCubeUnitBall`
* `Papers.«arxiv-2405.15992».isBounded_wkpUnitBallLp_of_le`,
  `Papers.«arxiv-2405.15992».isBounded_wkpUnitBallLp_of_continuous_rep`,
  `Papers.«arxiv-2405.15992».isBounded_wkpMultiUnitBall`,
  `Papers.«arxiv-2405.15992».isBounded_wkpToLp_wkpMultiUnitBall`
* `Papers.«arxiv-2405.15992».sumCubeBumps`, `Papers.«arxiv-2405.15992».sumCubeBumpsCont`
* `Papers.«arxiv-2405.15992».shiftedCubeBump_sum_mem_ckZeroCubeUnitBall`,
  `Papers.«arxiv-2405.15992».shiftedCubeBump_sum_mem_ckCubeUnitBall`,
  `Papers.«arxiv-2405.15992».shiftedCubeBump_sum_mem_wkpMultiUnitBall`

## Source correspondence

* `paper.tex` (`arXiv:2405.15992v2`), Appendix C.1
  (lines 1018–1156).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_15992

open MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal NNReal ContDiff Topology InnerProductSpace

/-! ### Boundedness of Cube Function-Space Unit Balls -/

theorem isBounded_ckCubeUnitBall (d k : ℕ) : Bornology.IsBounded (ckCubeUnitBall d k) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : C(unitCube d, ℝ))]
  refine ⟨1, fun g hg ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (ContinuousMap.norm_le (f := g) zero_le_one).mpr fun x ↦ ?_
  rw [mem_ckCubeUnitBall_iff] at hg
  obtain ⟨f, _, hgf, hbd⟩ := hg
  have h0 := hbd 0 (by simp [mem_multiIndexFinset_iff]) x.1 x.2
  rw [multiPartialDeriv_zero] at h0
  simpa [Real.norm_eq_abs, hgf x] using h0

theorem isBounded_ckZeroCubeUnitBall (d k : ℕ) : Bornology.IsBounded (ckZeroCubeUnitBall d k) :=
  (isBounded_ckCubeUnitBall d k).subset (ckZeroCubeUnitBall_subset_ckCubeUnitBall d k)

theorem isBounded_contCubeToLp_ckCubeUnitBall (d k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Bornology.IsBounded (contCubeToLp d p '' ckCubeUnitBall d k) :=
  (contCubeToLp d p).lipschitzWith.isBounded_image (isBounded_ckCubeUnitBall d k)

theorem isBounded_contCubeToLp_ckZeroCubeUnitBall (d k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Bornology.IsBounded (contCubeToLp d p '' ckZeroCubeUnitBall d k) :=
  (contCubeToLp d p).lipschitzWith.isBounded_image (isBounded_ckZeroCubeUnitBall d k)

private lemma eLpNorm_deriv_le_one_of_mem_wkpMultiUnitBall {d k : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {D : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hnorm : multiDerivSobolevENorm (volume.restrict (unitOpenCube d : Set _)) q d k D ≤ 1)
    {ν : Fin d → ℕ} (hν : ν ∈ multiIndexFinset d k) :
    eLpNorm (D ν) q (volume.restrict (unitOpenCube d : Set _)) ≤ 1 := by
  rw [multiDerivSobolevENorm_def] at hnorm
  split_ifs at hnorm with hq_top
  · subst hq_top
    have hle : eLpNorm (D ν) ⊤ (volume.restrict (unitOpenCube d : Set _)) ≤
        ⨆ μ ∈ multiIndexFinset d k, eLpNorm (D μ) ⊤ (volume.restrict (unitOpenCube d : Set _)) :=
      le_biSup (fun μ ↦ eLpNorm (D μ) ⊤ (volume.restrict (unitOpenCube d : Set _))) hν
    exact hle.trans hnorm
  · have hq1 : 1 ≤ q := Fact.out
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq1).ne' hq_top
    have hterm : eLpNorm (D ν) q (volume.restrict (unitOpenCube d : Set _)) ^ q.toReal ≤ 1 := by
      have hsingle : eLpNorm (D ν) q (volume.restrict (unitOpenCube d : Set _)) ^ q.toReal ≤
          ∑ μ ∈ multiIndexFinset d k,
            eLpNorm (D μ) q (volume.restrict (unitOpenCube d : Set _)) ^ q.toReal :=
        Finset.single_le_sum
          (f := fun μ ↦ eLpNorm (D μ) q (volume.restrict (unitOpenCube d : Set _)) ^ q.toReal)
          (fun _ _ ↦ by positivity) hν
      have hpow := ENNReal.rpow_le_rpow hnorm hq_pos.le
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one,
        ENNReal.one_rpow] at hpow
      exact hsingle.trans hpow
    have hback := ENNReal.rpow_le_rpow hterm (one_div_nonneg.mpr hq_pos.le)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one,
      ENNReal.one_rpow] at hback

private lemma eLpNorm_zero_le_one_of_mem_wkpMultiUnitBall {d k : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {u : TauCeti.Wkp volume (unitOpenCube d) q k} (hu : u ∈ wkpMultiUnitBall d k q) :
    eLpNorm (TauCeti.Wkp.value k u : EuclideanSpace ℝ (Fin d) → ℝ) q
      (volume.restrict (unitOpenCube d : Set _)) ≤ 1 := by
  rw [mem_wkpMultiUnitBall_iff] at hu
  obtain ⟨D, -, hweak, hnorm⟩ := hu
  have hD0 := (hasWeakMultiDeriv_iff.mp hweak).1
  rw [← eLpNorm_congr_ae hD0]
  have h0mem : (0 : Fin d → ℕ) ∈ multiIndexFinset d k := by simp [mem_multiIndexFinset_iff]
  exact eLpNorm_deriv_le_one_of_mem_wkpMultiUnitBall hnorm h0mem

theorem isBounded_wkpUnitBallLp_of_le (d k : ℕ) {p q : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ p)]
    (hpq : p ≤ q) :
    Bornology.IsBounded (wkpUnitBallLp d k q p) := by
  rw [Metric.isBounded_iff_subset_closedBall
    (0 : Lp ℝ p (volume.restrict (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d)))))]
  refine ⟨1, fun h hh ↦ ?_⟩
  rw [mem_wkpUnitBallLp_iff] at hh
  obtain ⟨u, hu, hae⟩ := hh
  have hu_le : eLpNorm (TauCeti.Wkp.value k u : EuclideanSpace ℝ (Fin d) → ℝ) q
      (volume.restrict (unitOpenCube d : Set _)) ≤ 1 :=
    eLpNorm_zero_le_one_of_mem_wkpMultiUnitBall hu
  have hp_le : eLpNorm (h : EuclideanSpace ℝ (Fin d) → ℝ) p
      (volume.restrict (unitOpenCube d : Set _)) ≤ 1 := by
    rw [eLpNorm_congr_ae hae]
    exact (eLpNorm_le_eLpNorm_of_exponent_le hpq).trans hu_le
  rw [Metric.mem_closedBall, dist_zero_right, Lp.norm_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hp_le)

private def multiIndexUpdate {d : ℕ} (i : Fin d) (ν : Fin d → ℕ) : Fin d → ℕ :=
  Function.update ν i (ν i + 1)

private lemma multiIndexLen_update {d : ℕ} (i : Fin d) (ν : Fin d → ℕ) :
    multiIndexLen (multiIndexUpdate i ν) = multiIndexLen ν + 1 := by
  rw [multiIndexLen_def, multiIndexLen_def,
    ← Finset.add_sum_erase _ (multiIndexUpdate i ν) (Finset.mem_univ i),
    ← Finset.add_sum_erase _ ν (Finset.mem_univ i)]
  have heq : ∑ j ∈ Finset.univ.erase i, multiIndexUpdate i ν j =
      ∑ j ∈ Finset.univ.erase i, ν j :=
    Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
  rw [heq, multiIndexUpdate, Function.update_self]
  omega

private lemma coordIteratedDeriv_zero_fun {d : ℕ} (i : Fin d)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    coordIteratedDeriv i 0 f = f :=
  funext (coordIteratedDeriv_zero i f)

private lemma update_eq_add_smul_single {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (i : Fin d) (t : ℝ) :
    WithLp.toLp 2 (Function.update x.ofLp i t) = x + (t - x i) • EuclideanSpace.single i 1 := by
  ext j
  by_cases hj : j = i
  · subst hj
    change Function.update x.ofLp j t j = x j + (t - x j) * (EuclideanSpace.single j (1 : ℝ)) j
    simp
  · change Function.update x.ofLp i t j = x j + (t - x i) * (EuclideanSpace.single i (1 : ℝ)) j
    simp [hj]

private lemma coordIteratedDeriv_succ {d : ℕ} (i : Fin d) (m : ℕ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    coordIteratedDeriv i (m + 1) g x = coordIteratedDeriv i 1 (coordIteratedDeriv i m g) x := by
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

private lemma coordIteratedDeriv_one_eq_fderiv {d : ℕ} (i : Fin d)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hg : DifferentiableAt ℝ g x) :
    coordIteratedDeriv i 1 g x = fderiv ℝ g x (EuclideanSpace.single i 1) := by
  rw [coordIteratedDeriv_def, iteratedDeriv_one]
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ x + (t - x i) • EuclideanSpace.single i 1
  have hfun : (fun t : ℝ ↦ g (WithLp.toLp 2 (Function.update x.ofLp i t))) = g ∘ γ := by
    ext t
    simp [γ, update_eq_add_smul_single]
  have hγ0 : γ (x i) = x := by simp [γ]
  have h1 : HasDerivAt (fun t : ℝ ↦ (t - x i) • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i 1) (x i) := by
    simpa [one_smul] using ((hasDerivAt_id (x i)).sub_const (x i)).smul_const
      (EuclideanSpace.single i (1 : ℝ))
  have hγ : HasDerivAt γ (EuclideanSpace.single i 1) (x i) := h1.const_add x
  have hfderiv : HasFDerivAt g (fderiv ℝ g x) (γ (x i)) := by
    rw [hγ0]
    exact hg.hasFDerivAt
  have hcomp : HasDerivAt (g ∘ γ) (fderiv ℝ g x (EuclideanSpace.single i 1)) (x i) :=
    hfderiv.comp_hasDerivAt (x i) hγ
  rw [hfun, hcomp.deriv]

private lemma contDiff_coordIteratedDeriv {d : ℕ} (i : Fin d) :
    ∀ (m : ℕ) {g : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ (⊤ : ℕ∞) g →
      ContDiff ℝ (⊤ : ℕ∞) (coordIteratedDeriv i m g)
  | 0, g, hg => by simpa [coordIteratedDeriv_zero_fun] using hg
  | m + 1, g, hg => by
    have hm := contDiff_coordIteratedDeriv i m hg
    have h1 : coordIteratedDeriv i 1 (coordIteratedDeriv i m g) =
        fun x ↦ fderiv ℝ (coordIteratedDeriv i m g) x (EuclideanSpace.single i 1) := by
      ext x
      exact coordIteratedDeriv_one_eq_fderiv i (hm.differentiable (by simp) x)
    have hsucc : coordIteratedDeriv i (m + 1) g =
        coordIteratedDeriv i 1 (coordIteratedDeriv i m g) :=
      funext (coordIteratedDeriv_succ i m g)
    rw [hsucc, h1]
    exact (hm.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

private lemma coordIteratedDeriv_one_comm {d : ℕ} (i j : Fin d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    coordIteratedDeriv i 1 (coordIteratedDeriv j 1 φ) =
      coordIteratedDeriv j 1 (coordIteratedDeriv i 1 φ) := by
  ext x
  have hd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hdj : coordIteratedDeriv j 1 φ = fun y ↦ fderiv ℝ φ y (EuclideanSpace.single j 1) :=
    funext fun y ↦ coordIteratedDeriv_one_eq_fderiv j (hd y)
  have hdi : coordIteratedDeriv i 1 φ = fun y ↦ fderiv ℝ φ y (EuclideanSpace.single i 1) :=
    funext fun y ↦ coordIteratedDeriv_one_eq_fderiv i (hd y)
  have hdf : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)
  rw [hdj, hdi,
    coordIteratedDeriv_one_eq_fderiv i ((hdf x).clm_apply (differentiableAt_const _)),
    coordIteratedDeriv_one_eq_fderiv j ((hdf x).clm_apply (differentiableAt_const _)),
    TauCeti.fderiv_clm_apply_const_apply (hdf x),
    TauCeti.fderiv_clm_apply_const_apply (hdf x)]
  exact (hφ.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

private lemma coordIteratedDeriv_comm {d : ℕ} (i j : Fin d) :
    ∀ (m n : ℕ) {φ : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ (⊤ : ℕ∞) φ →
      coordIteratedDeriv i m (coordIteratedDeriv j n φ) =
        coordIteratedDeriv j n (coordIteratedDeriv i m φ)
  | 0, _, _, _ => by simp [coordIteratedDeriv_zero_fun]
  | _ + 1, 0, _, _ => by simp [coordIteratedDeriv_zero_fun]
  | m + 1, n + 1, φ, hφ => by
    have h1 : ∀ k : ℕ, ∀ {ψ : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ (⊤ : ℕ∞) ψ →
        coordIteratedDeriv i 1 (coordIteratedDeriv j k ψ) =
          coordIteratedDeriv j k (coordIteratedDeriv i 1 ψ) := by
      intro k
      induction k with
      | zero => intro _ _; simp [coordIteratedDeriv_zero_fun]
      | succ k ihk =>
        intro ψ hψ
        have hstep1 : coordIteratedDeriv j (k + 1) ψ =
            coordIteratedDeriv j 1 (coordIteratedDeriv j k ψ) :=
          funext (coordIteratedDeriv_succ j k ψ)
        have hstep2 : coordIteratedDeriv j (k + 1) (coordIteratedDeriv i 1 ψ) =
            coordIteratedDeriv j 1 (coordIteratedDeriv j k (coordIteratedDeriv i 1 ψ)) :=
          funext (coordIteratedDeriv_succ j k _)
        rw [hstep1, coordIteratedDeriv_one_comm i j (contDiff_coordIteratedDeriv j k hψ),
          ihk hψ, ← hstep2]
    have hsucc : coordIteratedDeriv i (m + 1) (coordIteratedDeriv j (n + 1) φ) =
        coordIteratedDeriv i 1 (coordIteratedDeriv i m (coordIteratedDeriv j (n + 1) φ)) :=
      funext (coordIteratedDeriv_succ i m _)
    have hsucc2 : coordIteratedDeriv i (m + 1) φ =
        coordIteratedDeriv i 1 (coordIteratedDeriv i m φ) :=
      funext (coordIteratedDeriv_succ i m φ)
    rw [hsucc, coordIteratedDeriv_comm i j m (n + 1) hφ,
      h1 (n + 1) (contDiff_coordIteratedDeriv i m hφ), ← hsucc2]

private lemma tsupport_coordIteratedDeriv_subset {d : ℕ} (i : Fin d) (m : ℕ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    tsupport (coordIteratedDeriv i m φ) ⊆ tsupport φ := by
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport φ)
  by_contra hnot
  have hev : (fun t : ℝ ↦ φ (WithLp.toLp 2 (Function.update x.ofLp i t))) =ᶠ[𝓝 (x i)] 0 := by
    have hcont : Continuous (fun t : ℝ ↦ WithLp.toLp 2 (Function.update x.ofLp i t)) := by
      simp only [update_eq_add_smul_single]
      fun_prop
    have hx0 : WithLp.toLp 2 (Function.update x.ofLp i (x i)) = x := by
      rw [update_eq_add_smul_single]
      simp
    have hopen : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport φ).isOpen_compl
    filter_upwards [hcont.tendsto (x i) (hx0.symm ▸ hopen.mem_nhds hnot)] with t ht
    exact image_eq_zero_of_notMem_tsupport ht
  have hzero : coordIteratedDeriv i m φ x = 0 := by
    rw [coordIteratedDeriv_def]
    simpa using hev.iteratedDeriv_eq m
  exact hx hzero

private lemma multiPartialDeriv_update {d : ℕ} (i : Fin d) (ν : Fin d → ℕ)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    multiPartialDeriv (multiIndexUpdate i ν) φ =
      coordIteratedDeriv i 1 (multiPartialDeriv ν φ) := by
  have h1 : ∀ (r : ℕ) (emb : Fin r → Fin d) (j₀ : Fin r) (hjeq : emb j₀ = i)
      (ψ : EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ →
      Fin.foldr r (fun t g ↦
        coordIteratedDeriv (emb t) (if t = j₀ then ν (emb t) + 1 else ν (emb t)) g) ψ =
      coordIteratedDeriv i 1
        (Fin.foldr r (fun t g ↦ coordIteratedDeriv (emb t) (ν (emb t)) g) ψ) := by
    intro r
    induction r with
    | zero => intro _ j₀; exact Fin.elim0 j₀
    | succ r ih =>
      intro emb j₀ hjeq ψ hψ
      rw [Fin.foldr_succ, Fin.foldr_succ]
      have htail_cd : ∀ (ord : Fin r → ℕ),
          ContDiff ℝ (⊤ : ℕ∞) (Fin.foldr r (fun t g ↦
            coordIteratedDeriv (emb t.succ) (ord t) g) ψ) := by
        intro ord
        clear ih j₀ hjeq
        induction r with
        | zero => exact hψ
        | succ r' ihr =>
          rw [Fin.foldr_succ]
          exact contDiff_coordIteratedDeriv _ _ (ihr (emb ∘ Fin.succ) (ord ∘ Fin.succ))
      refine Fin.cases (fun h0 ↦ ?_) (fun j' hjs ↦ ?_) j₀ hjeq
      · have htail_eq : (fun t : Fin r ↦ fun g ↦
            coordIteratedDeriv (emb t.succ)
              (if t.succ = 0 then ν (emb t.succ) + 1 else ν (emb t.succ)) g) =
            fun t : Fin r ↦ fun g ↦ coordIteratedDeriv (emb t.succ) (ν (emb t.succ)) g := by
          funext t g
          simp [Fin.succ_ne_zero]
        simp only [↓reduceIte]
        rw [htail_eq, ← h0]
        exact funext (coordIteratedDeriv_succ (emb 0) (ν (emb 0)) _)
      · have hne0 : (0 : Fin (r + 1)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
        have hif0 : (if (0 : Fin (r + 1)) = j'.succ then ν (emb 0) + 1 else ν (emb 0)) =
            ν (emb 0) := ite_eq_right hne0
        have htail_if : (fun t : Fin r ↦ fun g ↦
            coordIteratedDeriv (emb t.succ)
              (if t.succ = j'.succ then ν (emb t.succ) + 1 else ν (emb t.succ)) g) =
            fun t : Fin r ↦ fun g ↦
              coordIteratedDeriv (emb t.succ)
                (if t = j' then ν (emb t.succ) + 1 else ν (emb t.succ)) g := by
          funext t g
          simp [Fin.succ_inj]
        rw [hif0, htail_if]
        have hih := ih (emb ∘ Fin.succ) j' hjs ψ hψ
        simp only [Function.comp_apply] at hih
        rw [hih]
        exact (coordIteratedDeriv_comm i (emb 0) 1 (ν (emb 0))
          (htail_cd (fun t ↦ ν (emb t.succ)))).symm
  rw [multiPartialDeriv_def, multiPartialDeriv_def]
  have hupd_eq : (fun j g ↦ coordIteratedDeriv j (multiIndexUpdate i ν j) g) =
      fun j g ↦ coordIteratedDeriv j (if j = i then ν j + 1 else ν j) g := by
    funext j g
    by_cases hj : j = i
    · subst hj
      simp [multiIndexUpdate]
    · simp [multiIndexUpdate, hj]
  rw [hupd_eq]
  exact h1 d id i rfl φ hφ

private def evalGradCLM {d : ℕ} :
    ∀ (m : ℕ), (Fin (m + 1) → Fin d) →
      TauCeti.IteratedGradient (EuclideanSpace ℝ (Fin d)) m →L[ℝ] ℝ
  | 0, ι => innerSL ℝ (EuclideanSpace.single (ι 0) 1)
  | m + 1, ι =>
      (evalGradCLM m (ι ∘ Fin.succ)).comp
        (ContinuousLinearMap.apply ℝ (TauCeti.IteratedGradient (EuclideanSpace ℝ (Fin d)) m)
          (EuclideanSpace.single (ι 0) 1))

private lemma norm_iteratedGradient_le_sum_evalGradCLM {d : ℕ} :
    ∀ (m : ℕ) (w : TauCeti.IteratedGradient (EuclideanSpace ℝ (Fin d)) m),
      ‖w‖ ≤ ∑ ι : Fin (m + 1) → Fin d, |evalGradCLM m ι w|
  | 0, w => by
      rw [EuclideanSpace.norm_eq]
      have hsq : ∑ i : Fin d, ‖w i‖ ^ 2 ≤ (∑ i : Fin d, |w i|) ^ 2 := by
        calc ∑ i : Fin d, ‖w i‖ ^ 2
            = ∑ i : Fin d, |w i| ^ 2 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Real.norm_eq_abs]
          _ ≤ (∑ i : Fin d, |w i|) ^ 2 := by
              have hle := Finset.sum_sq_le_sq_sum_of_nonneg (s := (Finset.univ : Finset (Fin d)))
                (f := fun i : Fin d ↦ |w i|) (fun _ _ ↦ abs_nonneg _)
              simpa using hle
      have hle : √(∑ i : Fin d, ‖w i‖ ^ 2) ≤ ∑ i : Fin d, |w i| :=
        Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, hsq⟩
      refine hle.trans_eq ?_
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin d)).symm
        (fun i : Fin d ↦ |w i|) (fun ι : Fin 1 → Fin d ↦ |evalGradCLM 0 ι w|) fun i ↦ ?_
      change |w i| = |⟪EuclideanSpace.single i (1 : ℝ), w⟫_ℝ|
      rw [EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul]
  | m + 1, w => by
      have hop : ‖w‖ ≤ ∑ i : Fin d, ‖w (EuclideanSpace.single i 1)‖ := by
        refine ContinuousLinearMap.opNorm_le_bound w
          (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun v ↦ ?_
        have hv : v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
          simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
            ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v).symm
        calc ‖w v‖
            = ‖∑ i : Fin d, v i • w (EuclideanSpace.single i 1)‖ := by
              conv_lhs => rw [hv, map_sum]
              simp only [map_smul]
          _ ≤ ∑ i : Fin d, ‖v i • w (EuclideanSpace.single i 1)‖ := norm_sum_le _ _
          _ = ∑ i : Fin d, |v i| * ‖w (EuclideanSpace.single i 1)‖ := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [norm_smul, Real.norm_eq_abs]
          _ ≤ ∑ i : Fin d, ‖v‖ * ‖w (EuclideanSpace.single i 1)‖ := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              exact mul_le_mul_of_nonneg_right
                ((Real.norm_eq_abs _).symm ▸ PiLp.norm_apply_le v i) (norm_nonneg _)
          _ = (∑ i : Fin d, ‖w (EuclideanSpace.single i 1)‖) * ‖v‖ := by
              rw [← Finset.mul_sum, mul_comm]
      have hih_sum : (∑ i : Fin d, ‖w (EuclideanSpace.single i 1)‖) ≤
          ∑ i : Fin d, ∑ ι' : Fin (m + 1) → Fin d,
            |evalGradCLM m ι' (w (EuclideanSpace.single i 1))| :=
        Finset.sum_le_sum fun i _ ↦
          norm_iteratedGradient_le_sum_evalGradCLM m (w (EuclideanSpace.single i 1))
      refine hop.trans (hih_sum.trans_eq ?_)
      rw [← Fintype.sum_prod_type']
      refine Finset.sum_nbij'
        (fun p : Fin d × (Fin (m + 1) → Fin d) ↦ Fin.cons p.1 p.2)
        (fun ι : Fin (m + 2) → Fin d ↦ (ι 0, ι ∘ Fin.succ))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
        (fun p _ ↦ by ext <;> rfl)
        (fun ι _ ↦ Fin.cons_self_tail ι)
        (fun p _ ↦ ?_)
      rfl

private def tupleToMultiIndex {d : ℕ} : ∀ {r : ℕ}, (Fin r → Fin d) → (Fin d → ℕ)
  | 0, _ => 0
  | _ + 1, ι => multiIndexUpdate (ι 0) (tupleToMultiIndex (ι ∘ Fin.succ))

private lemma multiIndexLen_tupleToMultiIndex {d : ℕ} :
    ∀ {r : ℕ} (ι : Fin r → Fin d), multiIndexLen (tupleToMultiIndex ι) = r
  | 0, _ => multiIndexLen_zero d
  | r + 1, ι => by
      rw [tupleToMultiIndex, multiIndexLen_update, multiIndexLen_tupleToMultiIndex (ι ∘ Fin.succ)]

private lemma hasWeakLineDerivOn_of_hasWeakMultiDeriv {d k : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {D : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hD_lp : ∀ μ ∈ multiIndexFinset d k,
      MemLp (D μ) q (volume.restrict (unitOpenCube d : Set _)))
    (hD_weak : HasWeakMultiDeriv k (unitOpenCube d) f D)
    {ν : Fin d → ℕ} (hν : multiIndexLen ν + 1 ≤ k) (i : Fin d) :
    TauCeti.HasWeakLineDerivOn volume (unitOpenCube d) (D ν) (D (multiIndexUpdate i ν))
      (EuclideanSpace.single i 1) := by
  have hq1 : 1 ≤ q := Fact.out
  have hν_mem : ν ∈ multiIndexFinset d k :=
    mem_multiIndexFinset_iff.mpr (by omega)
  have hupd_mem : multiIndexUpdate i ν ∈ multiIndexFinset d k :=
    mem_multiIndexFinset_iff.mpr (by rw [multiIndexLen_update]; exact hν)
  have hloc_u : LocallyIntegrableOn (D ν) (unitOpenCube d : Set _) volume :=
    MeasureTheory.Lp.locallyIntegrableOn ((hD_lp ν hν_mem).toLp (D ν)) hq1 |>.congr
      (hD_lp ν hν_mem).coeFn_toLp
  have hloc_u' : LocallyIntegrableOn (D (multiIndexUpdate i ν)) (unitOpenCube d : Set _) volume :=
    MeasureTheory.Lp.locallyIntegrableOn
      ((hD_lp (multiIndexUpdate i ν) hupd_mem).toLp _) hq1 |>.congr
      (hD_lp (multiIndexUpdate i ν) hupd_mem).coeFn_toLp
  rw [TauCeti.hasWeakLineDerivOn_iff hloc_u hloc_u']
  intro φ hφ hφc hφs
  have hline : ∀ x, lineDeriv ℝ φ x (EuclideanSpace.single i 1) = coordIteratedDeriv i 1 φ x :=
    fun x ↦ by
      rw [(hφ.differentiable (by simp) x).lineDeriv_eq_fderiv,
        coordIteratedDeriv_one_eq_fderiv i (hφ.differentiable (by simp) x)]
  have hline_eq : (fun x ↦ lineDeriv ℝ φ x (EuclideanSpace.single i 1) • D ν x) =
      fun x ↦ D ν x * coordIteratedDeriv i 1 φ x := by
    ext x
    rw [hline x, smul_eq_mul, mul_comm]
  have hmul1 := (hasWeakMultiDeriv_iff.mp hD_weak).2 ν hν_mem (coordIteratedDeriv i 1 φ)
    (contDiff_coordIteratedDeriv i 1 hφ)
    (HasCompactSupport.of_support_subset_isCompact hφc
      ((subset_tsupport _).trans (tsupport_coordIteratedDeriv_subset i 1 φ)))
    ((tsupport_coordIteratedDeriv_subset i 1 φ).trans hφs)
  have hmul2 := (hasWeakMultiDeriv_iff.mp hD_weak).2 (multiIndexUpdate i ν) hupd_mem φ
    hφ hφc hφs
  have hlhs_int : ∫ x, lineDeriv ℝ φ x (EuclideanSpace.single i 1) • D ν x =
      ∫ x in (unitOpenCube d : Set _), D ν x * coordIteratedDeriv i 1 φ x := by
    rw [hline_eq]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
    have h0 : coordIteratedDeriv i 1 φ x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hmem ↦
        hx ((tsupport_coordIteratedDeriv_subset i 1 φ).trans hφs hmem)
    simp [h0]
  have hrhs_int : -∫ x, φ x • D (multiIndexUpdate i ν) x =
      -∫ x in (unitOpenCube d : Set _), D (multiIndexUpdate i ν) x * φ x := by
    congr 1
    have hcomm : (fun x ↦ φ x • D (multiIndexUpdate i ν) x) =
        fun x ↦ D (multiIndexUpdate i ν) x * φ x := by
      ext x
      rw [smul_eq_mul, mul_comm]
    rw [hcomm]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
    have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hφs hmem)
    simp [h0]
  have hcomm_deriv : multiPartialDeriv ν (coordIteratedDeriv i 1 φ) =
      multiPartialDeriv (multiIndexUpdate i ν) φ := by
    rw [multiPartialDeriv_update i ν hφ]
    clear hloc_u hloc_u' hline hline_eq hmul1 hmul2 hlhs_int hrhs_int
    have hcomm : ∀ (r : ℕ) (emb : Fin r → Fin d) (ord : Fin r → ℕ)
        (ψ : EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ →
        Fin.foldr r (fun t g ↦ coordIteratedDeriv (emb t) (ord t) g)
          (coordIteratedDeriv i 1 ψ) =
        coordIteratedDeriv i 1
          (Fin.foldr r (fun t g ↦ coordIteratedDeriv (emb t) (ord t) g) ψ) := by
      intro r
      induction r with
      | zero => intro _ _ _ _; rfl
      | succ r ih =>
        intro emb ord ψ hψ
        rw [Fin.foldr_succ, Fin.foldr_succ]
        have hih := ih (emb ∘ Fin.succ) (ord ∘ Fin.succ) ψ hψ
        simp only [Function.comp_apply] at hih
        rw [hih]
        have htail : ContDiff ℝ (⊤ : ℕ∞) (Fin.foldr r (fun t g ↦
            coordIteratedDeriv (emb t.succ) (ord t.succ) g) ψ) := by
          clear ih hih
          induction r with
          | zero => exact hψ
          | succ r' ihr =>
            rw [Fin.foldr_succ]
            exact contDiff_coordIteratedDeriv _ _ (ihr (emb ∘ Fin.succ) (ord ∘ Fin.succ))
        exact coordIteratedDeriv_comm (emb 0) i (ord 0) 1 htail
    rw [multiPartialDeriv_def, multiPartialDeriv_def]
    exact hcomm d id ν φ hφ
  have hpart0 : ∫ x in (unitOpenCube d : Set _), D ν x * coordIteratedDeriv i 1 φ x =
      (-1 : ℝ) ^ multiIndexLen ν *
        ∫ x in (unitOpenCube d : Set _), f x * multiPartialDeriv (multiIndexUpdate i ν) φ x := by
    rwa [hcomm_deriv] at hmul1
  rw [hlhs_int, hrhs_int, hpart0, hmul2, multiIndexLen_update, pow_succ, mul_assoc, neg_one_mul,
    neg_mul_eq_mul_neg, neg_neg]

private lemma evalGradCLM_iteratedGradient_ae_eq {d : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)] :
    ∀ (m : ℕ) (u : TauCeti.Wkp volume (unitOpenCube d) q (m + 1))
      {D : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ},
      (∀ ν ∈ multiIndexFinset d (m + 1),
        MemLp (D ν) q (volume.restrict (unitOpenCube d : Set _))) →
      HasWeakMultiDeriv (m + 1) (unitOpenCube d) (TauCeti.Wkp.value (m + 1) u) D →
      ∀ ι : Fin (m + 1) → Fin d,
        (fun x ↦ evalGradCLM m ι (TauCeti.Wkp.iteratedGradient m u x))
          =ᵐ[volume.restrict (unitOpenCube d)] D (tupleToMultiIndex ι)
  | 0, u, D, hD_lp, hD_weak, ι => by
      have hweak_u : TauCeti.HasWeakLineDerivOn volume (unitOpenCube d)
          (TauCeti.Wkp.value 1 u)
          (fun x ↦ evalGradCLM 0 ι (TauCeti.Wkp.iteratedGradient 0 u x))
          (EuclideanSpace.single (ι 0) 1) := by
        have h0 := (TauCeti.Wkp.hasWeakFDerivOn_value u).hasWeakLineDerivOn
          (EuclideanSpace.single (ι 0) 1)
        refine h0.congr_ae_deriv (.of_forall fun x ↦ ?_)
        change inner ℝ (TauCeti.Wkp.iteratedGradient 0 u x) (EuclideanSpace.single (ι 0) 1) =
          inner ℝ (EuclideanSpace.single (ι 0) 1) (TauCeti.Wkp.iteratedGradient 0 u x)
        exact real_inner_comm _ _
      have hweak_D0 : TauCeti.HasWeakLineDerivOn volume (unitOpenCube d) (D 0)
          (D (multiIndexUpdate (ι 0) 0)) (EuclideanSpace.single (ι 0) 1) :=
        hasWeakLineDerivOn_of_hasWeakMultiDeriv hD_lp hD_weak
          (by rw [multiIndexLen_zero]) (ι 0)
      have hweak_D : TauCeti.HasWeakLineDerivOn volume (unitOpenCube d)
          (TauCeti.Wkp.value 1 u) (D (multiIndexUpdate (ι 0) 0))
          (EuclideanSpace.single (ι 0) 1) :=
        hweak_D0.congr_ae (hasWeakMultiDeriv_iff.mp hD_weak).1
      have htu : tupleToMultiIndex ι = multiIndexUpdate (ι 0) 0 := rfl
      rw [htu]
      exact hweak_u.ae_eq hweak_D
  | m + 1, u, D, hD_lp, hD_weak, ι => by
      let u_lo : TauCeti.Wkp volume (unitOpenCube d) q (m + 1) :=
        TauCeti.Wkp.lowerOrder (m + 1) u
      have hD_lp_lo : ∀ ν ∈ multiIndexFinset d (m + 1),
          MemLp (D ν) q (volume.restrict (unitOpenCube d : Set _)) :=
        fun ν hν ↦ hD_lp ν (mem_multiIndexFinset_iff.mpr
          ((mem_multiIndexFinset_iff.mp hν).trans (Nat.le_succ _)))
      have hD_weak_lo : HasWeakMultiDeriv (m + 1) (unitOpenCube d)
          (TauCeti.Wkp.value (m + 1) u_lo) D := by
        rw [hasWeakMultiDeriv_iff]
        have hval_eq : TauCeti.Wkp.value (m + 1) u_lo = TauCeti.Wkp.value (m + 2) u :=
          (TauCeti.Wkp.value_succ (m + 1) u).symm
        rw [hval_eq]
        exact ⟨(hasWeakMultiDeriv_iff.mp hD_weak).1, fun ν hν φ hφ hφc hφs ↦
          (hasWeakMultiDeriv_iff.mp hD_weak).2 ν
            (mem_multiIndexFinset_iff.mpr
              ((mem_multiIndexFinset_iff.mp hν).trans (Nat.le_succ _)))
            φ hφ hφc hφs⟩
      have ih := evalGradCLM_iteratedGradient_ae_eq m u_lo hD_lp_lo hD_weak_lo (ι ∘ Fin.succ)
      have hweak_grad : TauCeti.HasWeakLineDerivOn volume (unitOpenCube d)
          (TauCeti.Wkp.iteratedGradient m u_lo)
          (fun x ↦ TauCeti.Wkp.iteratedGradient (m + 1) u x (EuclideanSpace.single (ι 0) 1))
          (EuclideanSpace.single (ι 0) 1) :=
        (TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient m u).hasWeakLineDerivOn
          (EuclideanSpace.single (ι 0) 1)
      have hweak_eval : TauCeti.HasWeakLineDerivOn volume (unitOpenCube d)
          (fun x ↦ evalGradCLM m (ι ∘ Fin.succ) (TauCeti.Wkp.iteratedGradient m u_lo x))
          (fun x ↦ evalGradCLM (m + 1) ι (TauCeti.Wkp.iteratedGradient (m + 1) u x))
          (EuclideanSpace.single (ι 0) 1) :=
        hweak_grad.clm_comp (evalGradCLM m (ι ∘ Fin.succ))
      have hweak_eval_D : TauCeti.HasWeakLineDerivOn volume (unitOpenCube d)
          (D (tupleToMultiIndex (ι ∘ Fin.succ)))
          (fun x ↦ evalGradCLM (m + 1) ι (TauCeti.Wkp.iteratedGradient (m + 1) u x))
          (EuclideanSpace.single (ι 0) 1) :=
        hweak_eval.congr_ae ih
      have hlen : multiIndexLen (tupleToMultiIndex (ι ∘ Fin.succ)) + 1 ≤ m + 2 := by
        rw [multiIndexLen_tupleToMultiIndex (ι ∘ Fin.succ)]
      have hweak_D : TauCeti.HasWeakLineDerivOn volume (unitOpenCube d)
          (D (tupleToMultiIndex (ι ∘ Fin.succ)))
          (D (multiIndexUpdate (ι 0) (tupleToMultiIndex (ι ∘ Fin.succ))))
          (EuclideanSpace.single (ι 0) 1) :=
        hasWeakLineDerivOn_of_hasWeakMultiDeriv hD_lp hD_weak hlen (ι 0)
      have htu : tupleToMultiIndex ι =
          multiIndexUpdate (ι 0) (tupleToMultiIndex (ι ∘ Fin.succ)) := rfl
      rw [htu]
      exact hweak_eval_D.ae_eq hweak_D

private lemma multiDerivSobolevENorm_lowerOrder_le {d : ℕ} (m : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    {D : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hnorm : multiDerivSobolevENorm (volume.restrict (unitOpenCube d : Set _)) q d (m + 1) D ≤ 1) :
    multiDerivSobolevENorm (volume.restrict (unitOpenCube d : Set _)) q d m D ≤ 1 := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict (unitOpenCube d : Set _)
  change multiDerivSobolevENorm μ q d (m + 1) D ≤ 1 at hnorm
  change multiDerivSobolevENorm μ q d m D ≤ 1
  rw [multiDerivSobolevENorm_def] at hnorm ⊢
  by_cases hq_top : q = ⊤
  · subst hq_top
    simp only [↓reduceIte] at hnorm ⊢
    rw [iSup₂_le_iff]
    intro ν hν
    have hν' : ν ∈ multiIndexFinset d (m + 1) :=
      mem_multiIndexFinset_iff.mpr ((mem_multiIndexFinset_iff.mp hν).trans (Nat.le_succ _))
    exact (le_iSup₂ (f := fun μ' _ ↦ eLpNorm (D μ') ⊤ μ) ν hν').trans hnorm
  · simp only [hq_top, ↓reduceIte] at hnorm ⊢
    have hq1 : 1 ≤ q := Fact.out
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq1).ne' hq_top
    have hsub : multiIndexFinset d m ⊆ multiIndexFinset d (m + 1) := fun ν hν ↦
      mem_multiIndexFinset_iff.mpr ((mem_multiIndexFinset_iff.mp hν).trans (Nat.le_succ _))
    have hsum_le : (∑ ν ∈ multiIndexFinset d m, eLpNorm (D ν) q μ ^ q.toReal) ≤
        ∑ ν ∈ multiIndexFinset d (m + 1), eLpNorm (D ν) q μ ^ q.toReal :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    exact (ENNReal.rpow_le_rpow hsum_le (one_div_nonneg.mpr hq_pos.le)).trans hnorm

private lemma norm_wkp_le_of_wkpMultiUnitBall {d : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)] :
    ∀ (k : ℕ) (u : TauCeti.Wkp volume (unitOpenCube d) q k),
      u ∈ wkpMultiUnitBall d k q → ‖u‖ ≤ (k + 1 : ℝ) * (d + 1 : ℝ) ^ k
  | 0, u, hu => by
      have he : eLpNorm (TauCeti.Wkp.value 0 u : EuclideanSpace ℝ (Fin d) → ℝ) q
          (volume.restrict (unitOpenCube d : Set _)) ≤ 1 :=
        eLpNorm_zero_le_one_of_mem_wkpMultiUnitBall hu
      have hnorm : ‖u‖ ≤ 1 := by
        have hv : TauCeti.Wkp.value 0 u = u := TauCeti.Wkp.value_zero u
        rw [← hv, Lp.norm_def]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using he)
      simpa using hnorm
  | m + 1, u, hu => by
      rw [mem_wkpMultiUnitBall_iff] at hu
      obtain ⟨D, hD_lp, hD_weak, hnorm⟩ := hu
      let u_lo : TauCeti.Wkp volume (unitOpenCube d) q m :=
        TauCeti.Wkp.lowerOrder m u
      have hwkp_lo : u_lo ∈ wkpMultiUnitBall d m q := by
        rw [mem_wkpMultiUnitBall_iff]
        refine ⟨D, fun ν hν ↦ hD_lp ν (mem_multiIndexFinset_iff.mpr
          ((mem_multiIndexFinset_iff.mp hν).trans (Nat.le_succ _))), ?_,
          multiDerivSobolevENorm_lowerOrder_le m q hnorm⟩
        rw [hasWeakMultiDeriv_iff]
        have hval_eq : TauCeti.Wkp.value m u_lo = TauCeti.Wkp.value (m + 1) u :=
          (TauCeti.Wkp.value_succ m u).symm
        rw [hval_eq]
        exact ⟨(hasWeakMultiDeriv_iff.mp hD_weak).1, fun ν hν φ hφ hφc hφs ↦
          (hasWeakMultiDeriv_iff.mp hD_weak).2 ν
            (mem_multiIndexFinset_iff.mpr
              ((mem_multiIndexFinset_iff.mp hν).trans (Nat.le_succ _)))
            φ hφ hφc hφs⟩
      have ih := norm_wkp_le_of_wkpMultiUnitBall m u_lo hwkp_lo
      have hgrad_le : ‖TauCeti.Wkp.iteratedGradient m u‖ ≤ (d : ℝ) ^ (m + 1) := by
        have hae_eval := evalGradCLM_iteratedGradient_ae_eq m u hD_lp hD_weak
        have hq1 : 1 ≤ q := Fact.out
        have heLp_le : eLpNorm (TauCeti.Wkp.iteratedGradient m u :
              EuclideanSpace ℝ (Fin d) →
              TauCeti.IteratedGradient (EuclideanSpace ℝ (Fin d)) m) q
            (volume.restrict (unitOpenCube d : Set _)) ≤
            ENNReal.ofReal ((d : ℝ) ^ (m + 1)) := by
          have hmono : eLpNorm (TauCeti.Wkp.iteratedGradient m u :
                EuclideanSpace ℝ (Fin d) →
                TauCeti.IteratedGradient (EuclideanSpace ℝ (Fin d)) m) q
              (volume.restrict (unitOpenCube d : Set _)) ≤
              eLpNorm (fun x ↦ ∑ ι : Fin (m + 1) → Fin d, |D (tupleToMultiIndex ι) x|) q
                (volume.restrict (unitOpenCube d : Set _)) := by
            refine eLpNorm_mono_ae_real (Lp.aestronglyMeasurable _) ?_
            have hall : ∀ᵐ x ∂volume.restrict (unitOpenCube d : Set _),
                ∀ ι : Fin (m + 1) → Fin d,
                  evalGradCLM m ι (TauCeti.Wkp.iteratedGradient m u x) =
                    D (tupleToMultiIndex ι) x :=
              ae_all_iff.mpr hae_eval
            filter_upwards [hall] with x hx
            refine (norm_iteratedGradient_le_sum_evalGradCLM m _).trans_eq ?_
            refine Finset.sum_congr rfl fun ι _ ↦ ?_
            rw [hx ι]
          have hsum_tri : eLpNorm
              (fun x ↦ ∑ ι : Fin (m + 1) → Fin d, |D (tupleToMultiIndex ι) x|) q
              (volume.restrict (unitOpenCube d : Set _)) ≤
              ∑ ι : Fin (m + 1) → Fin d,
                eLpNorm (fun x ↦ |D (tupleToMultiIndex ι) x|) q
                  (volume.restrict (unitOpenCube d : Set _)) := by
            have hfun_eq : (fun x ↦ ∑ ι : Fin (m + 1) → Fin d, |D (tupleToMultiIndex ι) x|) =
                ∑ ι : Fin (m + 1) → Fin d, fun x ↦ |D (tupleToMultiIndex ι) x| := by
              ext x
              simp [Finset.sum_apply]
            rw [hfun_eq]
            exact eLpNorm_sum_le hq1
          have hterm_le : ∀ ι : Fin (m + 1) → Fin d,
              eLpNorm (fun x ↦ |D (tupleToMultiIndex ι) x|) q
                (volume.restrict (unitOpenCube d : Set _)) ≤ 1 := by
            intro ι
            have hmem_ι : tupleToMultiIndex ι ∈ multiIndexFinset d (m + 1) :=
              mem_multiIndexFinset_iff.mpr
                (le_of_eq (multiIndexLen_tupleToMultiIndex ι))
            have hnorm_eq : eLpNorm (fun x ↦ |D (tupleToMultiIndex ι) x|) q
                (volume.restrict (unitOpenCube d : Set _)) =
                eLpNorm (D (tupleToMultiIndex ι)) q
                  (volume.restrict (unitOpenCube d : Set _)) :=
              eLpNorm_congr_norm_ae
                ((hD_lp _ hmem_ι).aestronglyMeasurable.norm)
                (hD_lp _ hmem_ι).aestronglyMeasurable
                (.of_forall fun x ↦ by simp [Real.norm_eq_abs])
            rw [hnorm_eq]
            exact eLpNorm_deriv_le_one_of_mem_wkpMultiUnitBall hnorm hmem_ι
          have hsum_one : (∑ ι : Fin (m + 1) → Fin d,
              eLpNorm (fun x ↦ |D (tupleToMultiIndex ι) x|) q
                (volume.restrict (unitOpenCube d : Set _))) ≤
              ENNReal.ofReal ((d : ℝ) ^ (m + 1)) := by
            calc ∑ ι : Fin (m + 1) → Fin d,
                  eLpNorm (fun x ↦ |D (tupleToMultiIndex ι) x|) q
                    (volume.restrict (unitOpenCube d : Set _))
                ≤ ∑ _ι : Fin (m + 1) → Fin d, (1 : ℝ≥0∞) :=
                  Finset.sum_le_sum fun ι _ ↦ hterm_le ι
              _ = ENNReal.ofReal ((d : ℝ) ^ (m + 1)) := by
                  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                    nsmul_eq_mul, mul_one]
                  rw [← ENNReal.ofReal_natCast]
                  congr 1
                  push_cast
                  rfl
          exact (hmono.trans hsum_tri).trans hsum_one
        rw [Lp.norm_def]
        exact ENNReal.toReal_le_of_le_ofReal (by positivity) heLp_le
      have hsplit := TauCeti.Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient m u
      have hpow_le : (d : ℝ) ^ (m + 1) ≤ (d + 1 : ℝ) ^ (m + 1) :=
        pow_le_pow_left₀ (Nat.cast_nonneg d) (by linarith) (m + 1)
      have hpow_mono : (d + 1 : ℝ) ^ m ≤ (d + 1 : ℝ) ^ (m + 1) :=
        pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) d]) (Nat.le_succ m)
      calc ‖u‖
          ≤ ‖u_lo‖ + ‖TauCeti.Wkp.iteratedGradient m u‖ := hsplit
        _ ≤ (m + 1 : ℝ) * (d + 1 : ℝ) ^ m + (d : ℝ) ^ (m + 1) := add_le_add ih hgrad_le
        _ ≤ (m + 1 : ℝ) * (d + 1 : ℝ) ^ (m + 1) + (d + 1 : ℝ) ^ (m + 1) := by
            refine add_le_add ?_ hpow_le
            exact mul_le_mul_of_nonneg_left hpow_mono (by positivity)
        _ = ((m + 1 : ℕ) + 1 : ℝ) * (d + 1 : ℝ) ^ (m + 1) := by
            push_cast
            ring

theorem isBounded_wkpMultiUnitBall (d k : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    Bornology.IsBounded (wkpMultiUnitBall d k q) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : TauCeti.Wkp volume (unitOpenCube d) q k)]
  refine ⟨(k + 1 : ℝ) * (d + 1 : ℝ) ^ k, fun u hu ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_wkp_le_of_wkpMultiUnitBall k u hu

theorem isBounded_wkpUnitBallLp_of_continuous_rep {d k : ℕ} {q p : ℝ≥0∞}
    [Fact (1 ≤ q)] [Fact (1 ≤ p)] (hd : 1 ≤ d)
    (hq : (1 < q ∧ q ≠ ⊤ ∧ (d : ℝ) < (k : ℝ) * q.toReal) ∨
      (q = ⊤ ∧ 1 ≤ k) ∨ (q = 1 ∧ d ≤ k)) :
    Bornology.IsBounded (wkpUnitBallLp d k q p) := by
  obtain ⟨C, hC_pos, hrep⟩ := wkp_unitOpenCube_continuous_rep hd hq
  rw [Metric.isBounded_iff_subset_closedBall
    (0 : Lp ℝ p (volume.restrict (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d)))))]
  refine ⟨C * ((k + 1 : ℝ) * (d + 1 : ℝ) ^ k), fun h hh ↦ ?_⟩
  rw [mem_wkpUnitBallLp_iff] at hh
  obtain ⟨u, hu, hae⟩ := hh
  obtain ⟨g, ⟨hg_ae, hg_bd⟩, _⟩ := hrep u
  have heq : h = contCubeToLp d p g := by
    apply Lp.ext
    filter_upwards [hae, hg_ae, contCubeToLp_ae_eq (d := d) p g] with x h1 h2 h3
    rw [h1, h2, ← h3]
  rw [heq, Metric.mem_closedBall, dist_zero_right]
  have hu_bd : ‖u‖ ≤ (k + 1 : ℝ) * (d + 1 : ℝ) ^ k :=
    norm_wkp_le_of_wkpMultiUnitBall k u hu
  calc ‖contCubeToLp d p g‖
      ≤ ‖g‖ := norm_contCubeToLp_le g
    _ ≤ C * ‖u‖ := hg_bd
    _ ≤ C * ((k + 1 : ℝ) * (d + 1 : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left hu_bd hC_pos.le

theorem isBounded_wkpToLp_wkpMultiUnitBall (d k : ℕ) {q p : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ p)]
    (hreg : p ≤ q ∨ (1 ≤ d ∧ ((1 < q ∧ q ≠ ⊤ ∧ (d : ℝ) < (k : ℝ) * q.toReal) ∨
      (q = ⊤ ∧ 1 ≤ k) ∨ (q = 1 ∧ d ≤ k)))) :
    Bornology.IsBounded (wkpToLp d k q p '' wkpMultiUnitBall d k q) := by
  rcases hreg with hpq | ⟨hd, hsob⟩
  · refine (isBounded_wkpUnitBallLp_of_le d k hpq).subset ?_
    rintro h ⟨u, hu, rfl⟩
    exact wkpToLp_mem_wkpUnitBallLp_of_le hpq hu
  · refine (isBounded_wkpUnitBallLp_of_continuous_rep hd hsob).subset ?_
    rintro h ⟨u, hu, rfl⟩
    exact wkpToLp_mem_wkpUnitBallLp_of_continuous_rep hd hsob hu

/-! ### Smooth Bump-Combination Membership in Cube Unit Balls -/

/-- Smooth finite sum $\sum_j \alpha_j \phi_{\gamma,j}$ on $\mathbb{R}^d$. -/
def sumCubeBumps {d N : ℕ} (hd : 1 ≤ d) (γ : ℝ) (α : Fin (cubeCellCount hd N) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin (cubeCellCount hd N), α j * shiftedCubeBump hd γ j x

theorem sumCubeBumps_def {d N : ℕ} (hd : 1 ≤ d) (γ : ℝ) (α : Fin (cubeCellCount hd N) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    sumCubeBumps hd γ α x = ∑ j : Fin (cubeCellCount hd N), α j * shiftedCubeBump hd γ j x := rfl

theorem contDiff_sumCubeBumps {d N : ℕ} (hd : 1 ≤ d) (γ : ℝ)
    (α : Fin (cubeCellCount hd N) → ℝ) {n : ℕ∞} :
    ContDiff ℝ n (sumCubeBumps hd γ α) := by
  refine ContDiff.sum fun j _ ↦ ?_
  exact contDiff_const.mul (contDiff_shiftedCubeBump hd γ j)

/-- Restricted continuous function `unitCube d → ℝ` given by `sumCubeBumps hd γ α`. -/
def sumCubeBumpsCont {d N : ℕ} (hd : 1 ≤ d) (γ : ℝ) (α : Fin (cubeCellCount hd N) → ℝ) :
    C(unitCube d, ℝ) :=
  ⟨fun x ↦ sumCubeBumps hd γ α x.1,
    (contDiff_sumCubeBumps hd γ α (n := (⊤ : ℕ∞))).continuous.comp continuous_subtype_val⟩

@[simp]
theorem sumCubeBumpsCont_apply {d N : ℕ} (hd : 1 ≤ d) (γ : ℝ)
    (α : Fin (cubeCellCount hd N) → ℝ) (x : unitCube d) :
    sumCubeBumpsCont hd γ α x = sumCubeBumps hd γ α x.1 := rfl

theorem sumCubeBumps_eq_zero_of_notMem_unitCube {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {γ : ℝ} (hγ1 : γ < 1) (α : Fin (cubeCellCount hd N) → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ unitCube d) :
    sumCubeBumps hd γ α x = 0 := by
  rw [sumCubeBumps_def]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hx_not : x ∉ openSubBox hd j := fun hxj ↦
    hx (unitOpenCube_subset_unitCube d (openSubBox_subset_unitOpenCube hd hN j hxj))
  rw [shiftedCubeBump_eq_zero_of_notMem hd hN hγ1 j hx_not, mul_zero]

theorem shiftedCubeBump_sum_mem_ckZeroCubeUnitBall {d N k : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {α : Fin (cubeCellCount hd N) → ℝ} {A : ℝ}
    (hA0 : 0 ≤ A) (hα : ∀ j : Fin (cubeCellCount hd N), |α j| ≤ A)
    (hder : A * (cubeBumpConst k * (2 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ k / (1 - γ) ^ k) ≤ 1) :
    sumCubeBumpsCont hd γ α ∈ ckZeroCubeUnitBall d k := by
  rw [mem_ckZeroCubeUnitBall_iff]
  refine ⟨sumCubeBumps hd γ α, contDiff_sumCubeBumps hd γ α,
    fun x hx ↦ sumCubeBumps_eq_zero_of_notMem_unitCube hd hN hγ1 α hx,
    fun _ ↦ rfl, fun ν hν x ↦ ?_⟩
  exact (abs_multiPartialDeriv_sum_shiftedCubeBump_le hd hN hγ0 hγ1 hA0 hα hν x).trans hder

theorem shiftedCubeBump_sum_mem_ckCubeUnitBall {d N k : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {α : Fin (cubeCellCount hd N) → ℝ} {A : ℝ}
    (hA0 : 0 ≤ A) (hα : ∀ j : Fin (cubeCellCount hd N), |α j| ≤ A)
    (hder : A * (cubeBumpConst k * (2 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ k / (1 - γ) ^ k) ≤ 1) :
    sumCubeBumpsCont hd γ α ∈ ckCubeUnitBall d k :=
  ckZeroCubeUnitBall_subset_ckCubeUnitBall d k
    (shiftedCubeBump_sum_mem_ckZeroCubeUnitBall hd hN hγ0 hγ1 hA0 hα hder)

theorem exists_wkp_sumCubeBumps {d N k : ℕ} (hd : 1 ≤ d) (γ : ℝ)
    (α : Fin (cubeCellCount hd N) → ℝ) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    ∃ u : TauCeti.Wkp volume (unitOpenCube d) q k,
      (TauCeti.Wkp.value k u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (unitOpenCube d)]
        sumCubeBumps hd γ α :=
  TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact k isOpen_univ
    ((contDiff_sumCubeBumps hd γ α (n := (k : ℕ∞))).contDiffOn) (isCompact_unitCube d)
    (unitOpenCube_subset_unitCube d) (Set.subset_univ _)

theorem shiftedCubeBump_sum_mem_wkpMultiUnitBall {d N k : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    {α : Fin (cubeCellCount hd N) → ℝ} {A : ℝ} (hA0 : 0 ≤ A)
    (hα : ∀ j : Fin (cubeCellCount hd N), |α j| ≤ A)
    (hder : ((k : ℝ) + 1) ^ (q⁻¹).toReal * (d : ℝ) ^ ((k : ℝ) * (q⁻¹).toReal) *
      (A * (cubeBumpConst k * (2 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ k / (1 - γ) ^ k)) ≤ 1) :
    ∃ u ∈ wkpMultiUnitBall d k q,
      (TauCeti.Wkp.value k u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (unitOpenCube d)]
        sumCubeBumps hd γ α := by
  obtain ⟨u, hu_ae⟩ := exists_wkp_sumCubeBumps hd γ α q
  refine ⟨u, ?_, hu_ae⟩
  let f := sumCubeBumps hd γ α
  let D : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ := fun ν ↦ multiPartialDeriv ν f
  let Bbound : ℝ := A * (cubeBumpConst k *
    (2 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ k / (1 - γ) ^ k)
  have hB0 : 0 ≤ Bbound := by
    have := cubeBumpConst_pos k
    have : 0 < 1 - γ := sub_pos.mpr hγ1
    positivity
  have hD_bd : ∀ ν ∈ multiIndexFinset d k, ∀ x : EuclideanSpace ℝ (Fin d), |D ν x| ≤ Bbound :=
    fun ν hν x ↦ abs_multiPartialDeriv_sum_shiftedCubeBump_le hd hN hγ0 hγ1 hA0 hα hν x
  have hD_cd : ∀ ν : Fin d → ℕ, ContDiff ℝ (⊤ : ℕ∞) (D ν) :=
    fun ν ↦ contDiff_multiPartialDeriv ν (contDiff_sumCubeBumps hd γ α)
  have hD_memLp : ∀ ν ∈ multiIndexFinset d k,
      MemLp (D ν) q (volume.restrict (unitOpenCube d : Set _)) := fun ν hν ↦
    MemLp.of_bound (hD_cd ν).continuous.aestronglyMeasurable Bbound
      (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hD_bd ν hν x)
  have hD_eLp : ∀ ν ∈ multiIndexFinset d k,
      eLpNorm (D ν) q (volume.restrict (unitOpenCube d : Set _)) ≤ ENNReal.ofReal Bbound := by
    intro ν hν
    have hle := eLpNorm_le_of_ae_bound
      (μ := volume.restrict (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))))
      (p := q) (hD_cd ν).continuous.aestronglyMeasurable
      (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hD_bd ν hν x)
    have huniv : volume.restrict (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))) Set.univ = 1 :=
      measure_univ
    rwa [huniv, ENNReal.one_rpow, one_mul] at hle
  have hweak_f : HasWeakMultiDeriv k (unitOpenCube d) f D :=
    hasWeakMultiDeriv_of_contDiff k (unitOpenCube d).isOpen.measurableSet
      (contDiff_sumCubeBumps hd γ α)
  have hweak_u : HasWeakMultiDeriv k (unitOpenCube d) (TauCeti.Wkp.value k u) D := by
    rw [hasWeakMultiDeriv_iff]
    refine ⟨(hasWeakMultiDeriv_iff.mp hweak_f).1.trans hu_ae.symm, fun ν hν φ hφ hφc hφs ↦ ?_⟩
    rw [(hasWeakMultiDeriv_iff.mp hweak_f).2 ν hν φ hφ hφc hφs]
    congr 1
    refine setIntegral_congr_ae (unitOpenCube d).isOpen.measurableSet ?_
    filter_upwards [ae_imp_of_ae_restrict hu_ae] with x hx hmem
    rw [hx hmem]
  rw [mem_wkpMultiUnitBall_iff]
  refine ⟨D, hD_memLp, hweak_u, ?_⟩
  rw [multiDerivSobolevENorm_def]
  split_ifs with hq_top
  · subst hq_top
    simp only [ENNReal.inv_top, ENNReal.toReal_zero, Real.rpow_zero, one_mul, mul_zero] at hder
    refine iSup₂_le fun ν hν ↦ (hD_eLp ν hν).trans (ENNReal.ofReal_le_one.mpr hder)
  · have hq1 : 1 ≤ q := Fact.out
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq1).ne' hq_top
    have hcard : ((multiIndexFinset d k).card : ℝ) ≤ ((k : ℝ) + 1) * (d : ℝ) ^ k := by
      exact_mod_cast card_multiIndexFinset_le hd k
    have hsum_le : (∑ ν ∈ multiIndexFinset d k,
        eLpNorm (D ν) q (volume.restrict (unitOpenCube d : Set _)) ^ q.toReal) ≤
        ENNReal.ofReal ((((k : ℝ) + 1) * (d : ℝ) ^ k) * Bbound ^ q.toReal) := by
      have h1 : (∑ ν ∈ multiIndexFinset d k,
          eLpNorm (D ν) q (volume.restrict (unitOpenCube d : Set _)) ^ q.toReal) ≤
          ∑ _ν ∈ multiIndexFinset d k, ENNReal.ofReal Bbound ^ q.toReal :=
        Finset.sum_le_sum fun ν hν ↦ ENNReal.rpow_le_rpow (hD_eLp ν hν) hq_pos.le
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_rpow_of_nonneg hB0 hq_pos.le,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at h1
      exact h1.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hB0 _)))
    have hpow_le := ENNReal.rpow_le_rpow hsum_le (one_div_nonneg.mpr hq_pos.le)
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hq_pos.le)] at hpow_le
    refine hpow_le.trans ?_
    rw [ENNReal.ofReal_le_one]
    have hrhs : ((((k : ℝ) + 1) * (d : ℝ) ^ k) * Bbound ^ q.toReal) ^ (1 / q.toReal) =
        ((k : ℝ) + 1) ^ (q⁻¹).toReal * (d : ℝ) ^ ((k : ℝ) * (q⁻¹).toReal) * Bbound := by
      have hd_nonneg : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hB0 _),
        Real.mul_rpow (by positivity) (pow_nonneg hd_nonneg _),
        ← Real.rpow_mul hB0, mul_one_div_cancel hq_pos.ne', Real.rpow_one,
        ← Real.rpow_natCast (d : ℝ) k, ← Real.rpow_mul hd_nonneg,
        one_div, ENNReal.toReal_inv]
    rwa [hrhs]

/-- Re-indexes a sum over `Fin (n + 1)` of shifted cube bumps into `sumCubeBumpsCont` with
zero-padded coefficients over `Fin (cubeCellCount hd N)`. -/
theorem sum_shiftedCubeBump_eq_sumCubeBumpsCont {d n N : ℕ} (hd : 1 ≤ d) (γ : ℝ)
    (hN : n + 1 ≤ cubeCellCount hd N)
    (bFun : Fin (n + 1) → C(unitCube d, ℝ))
    (hb : ∀ (j : Fin (n + 1)) (x : unitCube d),
      bFun j x = shiftedCubeBump hd γ ⟨j.1, lt_of_lt_of_le j.2 hN⟩ x.1)
    (α : Fin (n + 1) → ℝ) :
    (∑ j : Fin (n + 1), α j • bFun j : C(unitCube d, ℝ)) =
      sumCubeBumpsCont hd γ
        (fun j : Fin (cubeCellCount hd N) ↦ if hj : j.1 < n + 1 then α ⟨j.1, hj⟩ else 0) := by
  let emb : Fin (n + 1) → Fin (cubeCellCount hd N) :=
    fun j ↦ ⟨j.1, lt_of_lt_of_le j.2 hN⟩
  let cpad : Fin (cubeCellCount hd N) → ℝ :=
    fun j ↦ if hj : j.1 < n + 1 then α ⟨j.1, hj⟩ else 0
  ext x
  rw [ContinuousMap.coe_sum, Finset.sum_apply, sumCubeBumpsCont_apply, sumCubeBumps_def]
  have hmul_b : (∑ j : Fin (n + 1), (α j • bFun j : C(unitCube d, ℝ)) x) =
      ∑ j : Fin (n + 1), α j * shiftedCubeBump hd γ (emb j) x.1 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change α j * bFun j x = α j * shiftedCubeBump hd γ (emb j) x.1
    rw [hb j x]
  rw [hmul_b, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun j : Fin (cubeCellCount hd N) ↦ j.1 < n + 1)]
  have h0 : (∑ j ∈ Finset.univ.filter (fun j : Fin (cubeCellCount hd N) ↦ ¬ j.1 < n + 1),
      cpad j * shiftedCubeBump hd γ j x.1) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hnot := (Finset.mem_filter.mp hj).2
    dsimp [cpad]
    rw [dite_eq_right hnot, zero_mul]
  rw [h0, add_zero]
  refine Finset.sum_nbij' emb
    (fun j : Fin (cubeCellCount hd N) ↦
      if hj : j.1 < n + 1 then ⟨j.1, hj⟩ else ⟨0, Nat.zero_lt_succ n⟩)
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun j _ ↦ Fin.ext (by simp [emb, j.2]))
    (fun j hj ↦ by ext; simp [(Finset.mem_filter.mp hj).2, emb])
    (fun j _ ↦ by simp only [emb, j.2, ↓reduceDIte])

/-- Finite-$q$ `wkpMultiUnitBall` membership for a padded bump combination using the
`ℓ^q` coefficient norm `(∑ j, |α j| ^ q.toReal) ^ (1 / q.toReal)` rather than `ℓ^∞`. -/
theorem shiftedCubeBump_sum_mem_wkpMultiUnitBall_lqc {d n N k : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (hMN : n + 1 ≤ cubeCellCount hd N) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hq_top : q ≠ ⊤) [Fact (1 ≤ q)]
    (α : Fin (n + 1) → ℝ)
    (hder : ((k : ℝ) + 1) ^ (q⁻¹).toReal * (d : ℝ) ^ ((k : ℝ) * (q⁻¹).toReal) *
      ((cubeBumpConst k * (2 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ k / (1 - γ) ^ k) *
        (cubeCellCount hd N : ℝ) ^ (-(q⁻¹).toReal) *
        (∑ j : Fin (n + 1), |α j| ^ q.toReal) ^ (q⁻¹).toReal) ≤ 1) :
    let cpad : Fin (cubeCellCount hd N) → ℝ :=
      fun j ↦ if hj : j.1 < n + 1 then α ⟨j.1, hj⟩ else 0
    ∃ u ∈ wkpMultiUnitBall d k q,
      (TauCeti.Wkp.value k u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (unitOpenCube d)]
        sumCubeBumps hd γ cpad := by
  intro cpad
  let M : ℕ := cubeCellCount hd N
  let emb : Fin (n + 1) → Fin M := fun j ↦ ⟨j.1, lt_of_lt_of_le j.2 hMN⟩
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (lt_of_lt_of_le hN (le_cubeCellCount hd))
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  let Bderiv : ℝ := cubeBumpConst k * (2 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ k / (1 - γ) ^ k
  have hBderiv0 : 0 ≤ Bderiv := by
    have := cubeBumpConst_pos k
    have : 0 < 1 - γ := sub_pos.mpr hγ1
    positivity
  let lq : ℝ := (∑ j : Fin (n + 1), |α j| ^ q.toReal) ^ (q⁻¹).toReal
  let g := sumCubeBumps hd γ cpad
  let D : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ := fun ν ↦ multiPartialDeriv ν g
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := contDiff_sumCubeBumps hd γ cpad
  have hDg_cd : ∀ ν : Fin d → ℕ, ContDiff ℝ (⊤ : ℕ∞) (D ν) :=
    fun ν ↦ contDiff_multiPartialDeriv ν hg_cd
  have hDg_eLp : ∀ ν ∈ multiIndexFinset d k,
      eLpNorm (D ν) q (volume.restrict (unitOpenCube d : Set _)) ≤
        ENNReal.ofReal (Bderiv * (M : ℝ) ^ (-(q⁻¹).toReal) * lq) := by
    intro ν hν
    have h_eLp_lt : eLpNorm (D ν) q (volume.restrict (unitOpenCube d : Set _)) ^ q.toReal ≤
        ENNReal.ofReal (Bderiv ^ q.toReal * (M : ℝ)⁻¹ * ∑ j : Fin (n + 1), |α j| ^ q.toReal) := by
      let μ := volume.restrict (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d)))
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top
        (hDg_cd ν).continuous.aestronglyMeasurable,
        ← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
      let E : Fin M → Set (EuclideanSpace ℝ (Fin d)) := fun j ↦ openSubBox hd j
      have hE_meas : ∀ j : Fin M, MeasurableSet (E j) := fun j ↦ measurableSet_openSubBox hd j
      have hE_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin M)) E := by
        intro j _ j' _ hjne
        exact pairwise_disjoint_openSubBox hd hN hjne
      have h_mu_E : ∀ j : Fin M, μ (E j) = ENNReal.ofReal ((M : ℝ)⁻¹) := fun j ↦ by
        rw [Measure.restrict_apply (hE_meas j),
          Set.inter_eq_left.mpr (openSubBox_subset_unitOpenCube hd hN j),
          volume_openSubBox hd j, one_div]
      have hDg_sum : ∀ x, D ν x = ∑ j : Fin M,
          cpad j * multiPartialDeriv ν (shiftedCubeBump hd γ j) x := fun x ↦
        multiPartialDeriv_sum_shiftedCubeBump hd γ cpad ν x
      have hcongr_ind : (fun x ↦ ‖D ν x‖ₑ ^ q.toReal) =
          (⋃ j : Fin M, E j).indicator (fun x ↦ ‖D ν x‖ₑ ^ q.toReal) := by
        ext x
        by_cases hx : x ∈ ⋃ j : Fin M, E j
        · simp [hx]
        · have hnot : ∀ j : Fin M, x ∉ openSubBox hd j :=
            fun j hj ↦ hx (Set.mem_iUnion.mpr ⟨j, hj⟩)
          have h0 : D ν x = 0 := by
            rw [hDg_sum x]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            rw [multiPartialDeriv_shiftedCubeBump_eq_zero_of_notMem hd hN hγ1 j ν (hnot j),
              mul_zero]
          rw [Set.indicator_of_notMem hx, h0, eNorm_zero, ENNReal.zero_rpow_of_pos hq_pos]
      rw [hcongr_ind, lintegral_indicator (MeasurableSet.iUnion hE_meas),
        show (⋃ j : Fin M, E j) = ⋃ j ∈ (Finset.univ : Finset (Fin M)), E j by simp,
        lintegral_biUnion_finset (by simpa using hE_disj) (fun j _ ↦ hE_meas j)]
      have hterm_E : ∀ j : Fin M, (∫⁻ x in E j, ‖D ν x‖ₑ ^ q.toReal ∂μ) ≤
          ENNReal.ofReal (Bderiv ^ q.toReal * (M : ℝ)⁻¹ * |cpad j| ^ q.toReal) := by
        intro j
        have hpt_E : ∀ x ∈ E j, ‖D ν x‖ₑ ^ q.toReal ≤
            ENNReal.ofReal (Bderiv ^ q.toReal * |cpad j| ^ q.toReal) := by
          intro x hx
          have hsingle : D ν x = cpad j * multiPartialDeriv ν (shiftedCubeBump hd γ j) x := by
            rw [hDg_sum x]
            refine Finset.sum_eq_single j (fun j' _ hjne ↦ ?_)
              (fun hnot ↦ (hnot (Finset.mem_univ _)).elim)
            have hx_not : x ∉ openSubBox hd j' :=
              Set.disjoint_left.mp (pairwise_disjoint_openSubBox hd hN hjne.symm) hx
            rw [multiPartialDeriv_shiftedCubeBump_eq_zero_of_notMem hd hN hγ1 j' ν hx_not,
              mul_zero]
          have hval_le : |D ν x| ≤ Bderiv * |cpad j| := by
            rw [hsingle, abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right
              (abs_multiPartialDeriv_shiftedCubeBump_le hd hN hγ0 hγ1 j hν x) (abs_nonneg _)
          rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq_pos.le]
          refine ENNReal.ofReal_le_ofReal ?_
          calc
            |D ν x| ^ q.toReal ≤ (Bderiv * |cpad j|) ^ q.toReal :=
              Real.rpow_le_rpow (abs_nonneg _) hval_le hq_pos.le
            _ = Bderiv ^ q.toReal * |cpad j| ^ q.toReal := Real.mul_rpow hBderiv0 (abs_nonneg _)
        calc
          ∫⁻ x in E j, ‖D ν x‖ₑ ^ q.toReal ∂μ
            ≤ ∫⁻ _x in E j, ENNReal.ofReal (Bderiv ^ q.toReal * |cpad j| ^ q.toReal) ∂μ :=
              setLIntegral_mono_ae' (hE_meas j) (.of_forall hpt_E)
          _ = ENNReal.ofReal (Bderiv ^ q.toReal * |cpad j| ^ q.toReal) * μ (E j) :=
              setLIntegral_const (E j) _
          _ = ENNReal.ofReal (Bderiv ^ q.toReal * (M : ℝ)⁻¹ * |cpad j| ^ q.toReal) := by
              rw [h_mu_E j, ← ENNReal.ofReal_mul (by positivity)]
              congr 1; ring
      have hsum_bd : ∑ j : Fin M, |cpad j| ^ q.toReal = ∑ j : Fin (n + 1), |α j| ^ q.toReal := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin M ↦ j.1 < n + 1)]
        have h0 : (∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ ¬ j.1 < n + 1),
            |cpad j| ^ q.toReal) = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hnot := (Finset.mem_filter.mp hj).2
          dsimp [cpad]
          rw [dite_eq_right hnot, abs_zero, Real.zero_rpow hq_pos.ne']
        rw [h0, add_zero]
        refine (Finset.sum_nbij' emb
          (fun j : Fin M ↦ if hj : j.1 < n + 1 then ⟨j.1, hj⟩ else ⟨0, Nat.zero_lt_succ n⟩)
          (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun j _ ↦ Fin.ext (by simp [emb, j.2]))
          (fun j hj ↦ by ext; simp [(Finset.mem_filter.mp hj).2, emb])
          (fun j _ ↦ by simp only [cpad, emb, j.2, ↓reduceDIte])).symm
      calc
        ∑ j : Fin M, ∫⁻ x in E j, ‖D ν x‖ₑ ^ q.toReal ∂μ
          ≤ ∑ j : Fin M, ENNReal.ofReal (Bderiv ^ q.toReal * (M : ℝ)⁻¹ * |cpad j| ^ q.toReal) :=
            Finset.sum_le_sum fun j _ ↦ hterm_E j
        _ = ENNReal.ofReal (Bderiv ^ q.toReal * (M : ℝ)⁻¹ * ∑ j : Fin M, |cpad j| ^ q.toReal) := by
            rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity, ← Finset.mul_sum]
        _ = ENNReal.ofReal (Bderiv ^ q.toReal * (M : ℝ)⁻¹ * ∑ j : Fin (n + 1), |α j| ^ q.toReal) :=
            by rw [hsum_bd]
    have hpow_back := ENNReal.rpow_le_rpow h_eLp_lt (one_div_nonneg.mpr hq_pos.le)
    have hsum_nn : 0 ≤ ∑ j : Fin (n + 1), |α j| ^ q.toReal :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hq_pos.le)] at hpow_back
    refine hpow_back.trans_eq ?_
    congr 1
    rw [Real.mul_rpow (by positivity) hsum_nn,
      Real.mul_rpow (Real.rpow_nonneg hBderiv0 _) (inv_nonneg.mpr hM_pos.le),
      ← Real.rpow_mul hBderiv0, mul_one_div_cancel hq_pos.ne', Real.rpow_one,
      Real.inv_rpow hM_pos.le, ← Real.rpow_neg hM_pos.le]
    simp only [lq, one_div, ENNReal.toReal_inv]
  obtain ⟨u, hu_ae⟩ := exists_wkp_sumCubeBumps hd γ cpad q
  refine ⟨u, ?_, hu_ae⟩
  have hweak_g : HasWeakMultiDeriv k (unitOpenCube d) g D :=
    hasWeakMultiDeriv_of_contDiff k (unitOpenCube d).isOpen.measurableSet hg_cd
  have hweak_u : HasWeakMultiDeriv k (unitOpenCube d) (TauCeti.Wkp.value k u) D := by
    rw [hasWeakMultiDeriv_iff]
    refine ⟨(hasWeakMultiDeriv_iff.mp hweak_g).1.trans hu_ae.symm, fun ν hν φ hφ hφc hφs ↦ ?_⟩
    rw [(hasWeakMultiDeriv_iff.mp hweak_g).2 ν hν φ hφ hφc hφs]
    congr 1
    refine setIntegral_congr_ae (unitOpenCube d).isOpen.measurableSet ?_
    filter_upwards [ae_imp_of_ae_restrict hu_ae] with x hx hxU
    rw [hx hxU]
  rw [mem_wkpMultiUnitBall_iff]
  refine ⟨D, fun ν hν ↦ memLp_iff.mpr ((hDg_eLp ν hν).trans_lt ENNReal.ofReal_lt_top),
    hweak_u, ?_⟩
  rw [multiDerivSobolevENorm_def, ite_eq_right hq_top]
  have hcard : ((multiIndexFinset d k).card : ℝ) ≤ ((k : ℝ) + 1) * (d : ℝ) ^ k := by
    exact_mod_cast card_multiIndexFinset_le hd k
  have hsum_le : (∑ ν ∈ multiIndexFinset d k,
      eLpNorm (D ν) q (volume.restrict (unitOpenCube d : Set _)) ^ q.toReal) ≤
      ENNReal.ofReal ((((k : ℝ) + 1) * (d : ℝ) ^ k) *
        (Bderiv * (M : ℝ) ^ (-(q⁻¹).toReal) * lq) ^ q.toReal) := by
    have h1 : (∑ ν ∈ multiIndexFinset d k,
        eLpNorm (D ν) q (volume.restrict (unitOpenCube d : Set _)) ^ q.toReal) ≤
        ∑ _ν ∈ multiIndexFinset d k,
          ENNReal.ofReal (Bderiv * (M : ℝ) ^ (-(q⁻¹).toReal) * lq) ^ q.toReal :=
      Finset.sum_le_sum fun ν hν ↦ ENNReal.rpow_le_rpow (hDg_eLp ν hν) hq_pos.le
    rw [Finset.sum_const, nsmul_eq_mul,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hq_pos.le,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at h1
    exact h1.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg (by positivity) _)))
  have hpow_le := ENNReal.rpow_le_rpow hsum_le (one_div_nonneg.mpr hq_pos.le)
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hq_pos.le)] at hpow_le
  refine hpow_le.trans ?_
  rw [ENNReal.ofReal_le_one]
  have hd_nonneg : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
  have h_base_nn : 0 ≤ Bderiv * (M : ℝ) ^ (-(q⁻¹).toReal) * lq := by positivity
  have hrhs : ((((k : ℝ) + 1) * (d : ℝ) ^ k) *
        (Bderiv * (M : ℝ) ^ (-(q⁻¹).toReal) * lq) ^ q.toReal) ^ (1 / q.toReal) =
      ((k : ℝ) + 1) ^ (q⁻¹).toReal * (d : ℝ) ^ ((k : ℝ) * (q⁻¹).toReal) *
        (Bderiv * (M : ℝ) ^ (-(q⁻¹).toReal) * lq) := by
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg h_base_nn _),
      Real.mul_rpow (by positivity) (pow_nonneg hd_nonneg _),
      ← Real.rpow_mul h_base_nn, mul_one_div_cancel hq_pos.ne', Real.rpow_one,
      ← Real.rpow_natCast (d : ℝ) k, ← Real.rpow_mul hd_nonneg,
      one_div, ENNReal.toReal_inv]
  rwa [hrhs]

end Papers.arxiv_2405_15992

end
