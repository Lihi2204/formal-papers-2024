module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Valette, Guillaume Valette, "A remark
   on $\mathscr{C}^\infty$ definable equivalence", arXiv:2403.03164,
   https://arxiv.org/abs/2403.03164, DOI: https://doi.org/10.4064/ap230321-10-8. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.PositiveMinorant
public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.TangentDistance

import Papers.arxiv_2403_03164.BallMinorant

/-!
# Definable Tangent-Subspace Semigap Minorant

Establishes first-order definability of the tangent-bundle graph of a `C^{sM}` (`1 ≤ sM`)
`D`-definable embedded submanifold `M ⊆ EuclideanSpace ℝ (Fin n)` via tangent-cone coincidence,
and derives a uniform positive continuous `D`-definable ball minorant controlling
`Manifold.subspaceSemigap (T_{y₂} M) (T_{y₁} M) ≤ η y₁` for `η ∈ 𝒟⁺(M)`.

## Main declarations

- `Papers.arxiv_2403_03164.exists_tangent_semigap_minorant`: given a closed `D`-definable `C^{sM}`
  (`1 ≤ sM`) submanifold `M`, `η ∈ 𝒟⁺(M)`, and `C : ℝ`, produces `δ ∈ 𝒟⁺(ℝ^n)` with `δ < 1`
  such that whenever `y₁ ∈ M`, `‖y₁ - z‖ ≤ C`, `y₂ ∈ M`, and `‖y₂ - y₁‖ < 2 * δ z`, we have
  `Manifold.subspaceSemigap (euclideanTangentSubspace M y₂) (euclideanTangentSubspace M y₁) ≤ η y₁`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2403.03164`):

- Section 2, Corollary 2.3 proof (lines 259–272, inequality `(a2)`):
  `exists_tangent_semigap_minorant`.

## Formalization Notes

None.
-/

public section

open Set Filter Topology
open scoped ContDiff Manifold

namespace Papers.arxiv_2403_03164

/-! ### Definability of the Embedded Tangent Bundle -/

private lemma isDefinableEuclidean_tangentGraph {D : Real.OMinimalStructure} {n d : ℕ}
    {sM : ℕ∞ω} (hsM : 1 ≤ sM) {M : Set (EuclideanSpace ℝ (Fin n))}
    (hM_def : D.IsDefinableEuclidean M)
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) sM d M) :
    D.IsDefinableEuclidean {p : EuclideanSpace ℝ (Fin (n + n)) |
      WithLp.toLp 2 (Real.OMinimalStructure.splitLeft p.ofLp) ∈ M ∧
      WithLp.toLp 2 (Real.OMinimalStructure.splitRight p.ofLp) ∈
        Manifold.euclideanTangentSubspace M
          (WithLp.toLp 2 (Real.OMinimalStructure.splitLeft p.ofLp))} := by
  let U_amb := Real.OMinimalStructure.IsDefinableEuclidean.univ D (((n + n) + 1) + (1 + n))
  let yMap : EuclideanSpace ℝ (Fin (((n + n) + 1) + (1 + n))) → EuclideanSpace ℝ (Fin n) :=
    fun w ↦ WithLp.toLp 2
      (Real.OMinimalStructure.splitLeft (Fin.init (Real.OMinimalStructure.splitLeft w.ofLp)))
  let vMap : EuclideanSpace ℝ (Fin (((n + n) + 1) + (1 + n))) → EuclideanSpace ℝ (Fin n) :=
    fun w ↦ WithLp.toLp 2
      (Real.OMinimalStructure.splitRight (Fin.init (Real.OMinimalStructure.splitLeft w.ofLp)))
  let εFun : EuclideanSpace ℝ (Fin (((n + n) + 1) + (1 + n))) → ℝ :=
    fun w ↦ Real.OMinimalStructure.splitLeft w.ofLp (Fin.last (n + n))
  let cFun : EuclideanSpace ℝ (Fin (((n + n) + 1) + (1 + n))) → ℝ :=
    fun w ↦ Real.OMinimalStructure.splitLeft (Real.OMinimalStructure.splitRight w.ofLp) 0
  let zMap : EuclideanSpace ℝ (Fin (((n + n) + 1) + (1 + n))) → EuclideanSpace ℝ (Fin n) :=
    fun w ↦ WithLp.toLp 2
      (Real.OMinimalStructure.splitRight (Real.OMinimalStructure.splitRight w.ofLp))
  have hyMap : D.IsDefinableEuclideanMap Set.univ yMap :=
    Real.OMinimalStructure.IsDefinableEuclideanMap.of_coord U_amb fun i ↦
      (Real.OMinimalStructure.IsDefinableEuclideanFun.coord U_amb
        (Fin.castAdd (1 + n) (Fin.castAdd n i).castSucc)).congr fun _ _ ↦ rfl
  have hvMap : D.IsDefinableEuclideanMap Set.univ vMap :=
    Real.OMinimalStructure.IsDefinableEuclideanMap.of_coord U_amb fun i ↦
      (Real.OMinimalStructure.IsDefinableEuclideanFun.coord U_amb
        (Fin.castAdd (1 + n) (Fin.natAdd n i).castSucc)).congr fun _ _ ↦ rfl
  have hεFun : D.IsDefinableEuclideanFun Set.univ εFun :=
    Real.OMinimalStructure.IsDefinableEuclideanFun.coord U_amb
      (Fin.castAdd (1 + n) (Fin.last (n + n)))
  have hcFun : D.IsDefinableEuclideanFun Set.univ cFun :=
    Real.OMinimalStructure.IsDefinableEuclideanFun.coord U_amb
      (Fin.natAdd ((n + n) + 1) (Fin.castAdd n 0))
  have hzMap : D.IsDefinableEuclideanMap Set.univ zMap :=
    Real.OMinimalStructure.IsDefinableEuclideanMap.of_coord U_amb fun i ↦
      (Real.OMinimalStructure.IsDefinableEuclideanFun.coord U_amb
        (Fin.natAdd ((n + n) + 1) (Fin.natAdd 1 i))).congr fun _ _ ↦ rfl
  have hzM : D.IsDefinableEuclidean
      {w : EuclideanSpace ℝ (Fin (((n + n) + 1) + (1 + n))) | zMap w ∈ M} :=
    (Real.OMinimalStructure.IsDefinableEuclidean.preimage hzMap hM_def).of_eq
      (Set.ext fun w ↦ by simp)
  have hdist1 : D.IsDefinableEuclidean
      {w : EuclideanSpace ℝ (Fin (((n + n) + 1) + (1 + n))) | ‖zMap w - yMap w‖ < εFun w} :=
    (Real.OMinimalStructure.IsDefinableEuclidean.lt_fun (hzMap.sub hyMap).norm hεFun).of_eq
      (Set.ext fun w ↦ by simp)
  have hdist2 : D.IsDefinableEuclidean
      {w : EuclideanSpace ℝ (Fin (((n + n) + 1) + (1 + n))) |
        ‖cFun w • (zMap w - yMap w) - vMap w‖ < εFun w} :=
    (Real.OMinimalStructure.IsDefinableEuclidean.lt_fun
      ((Real.OMinimalStructure.IsDefinableEuclideanMap.smul hcFun
        (hzMap.sub hyMap)).sub hvMap).norm hεFun).of_eq (Set.ext fun w ↦ by simp)
  have hInner_eucl : D.IsDefinableEuclidean
      {w : EuclideanSpace ℝ (Fin (((n + n) + 1) + (1 + n))) |
        zMap w ∈ M ∧ ‖zMap w - yMap w‖ < εFun w ∧
          ‖cFun w • (zMap w - yMap w) - vMap w‖ < εFun w} :=
    hzM.inter (hdist1.inter hdist2)
  have hInner_ex : D.IsDefinable {u : Fin ((n + n) + 1) → ℝ |
      ∃ (c : ℝ) (z : EuclideanSpace ℝ (Fin n)), z ∈ M ∧
        ‖z - WithLp.toLp 2 (Real.OMinimalStructure.splitLeft (Fin.init u))‖ <
          u (Fin.last (n + n)) ∧
        ‖c • (z - WithLp.toLp 2 (Real.OMinimalStructure.splitLeft (Fin.init u))) -
          WithLp.toLp 2 (Real.OMinimalStructure.splitRight (Fin.init u))‖ <
            u (Fin.last (n + n))} := by
    refine ((Real.OMinimalStructure.isDefinableEuclidean_iff.mp
      hInner_eucl).exists_append).of_eq (Set.ext fun u ↦ ?_)
    simp only [Set.mem_ofPred_eq, yMap, vMap, εFun, cFun, zMap,
      Real.OMinimalStructure.splitLeft_append, Real.OMinimalStructure.splitRight_append]
    constructor
    · rintro ⟨cz, hz⟩
      exact ⟨Real.OMinimalStructure.splitLeft cz 0,
        WithLp.toLp 2 (Real.OMinimalStructure.splitRight cz), hz⟩
    · rintro ⟨c, z, hzM', hd1, hd2⟩
      refine ⟨Fin.append ![c] z.ofLp, ?_⟩
      have hc0 : Real.OMinimalStructure.splitLeft (Fin.append ![c] z.ofLp) 0 = c := by
        change (Fin.append ![c] z.ofLp) (Fin.castAdd n 0) = c
        rw [Fin.append_left]
        rfl
      have hz0 :
          WithLp.toLp 2 (Real.OMinimalStructure.splitRight (Fin.append ![c] z.ofLp)) = z := by
        rw [Real.OMinimalStructure.splitRight_append, WithLp.toLp_ofLp]
      simpa only [hc0, hz0] using And.intro hzM' (And.intro hd1 hd2)
  have hle0 : D.IsDefinable {u : Fin ((n + n) + 1) → ℝ | u (Fin.last (n + n)) ≤ 0} :=
    Real.OMinimalStructure.IsDefinable.coord_le_const D (Fin.last (n + n)) 0
  have hCone : D.IsDefinable {p : Fin (n + n) → ℝ |
      WithLp.toLp 2 (Real.OMinimalStructure.splitRight p) ∈ tangentConeAt ℝ M
        (WithLp.toLp 2 (Real.OMinimalStructure.splitLeft p))} := by
    refine (hle0.union hInner_ex).forall_append.of_eq (Set.ext fun p ↦ ?_)
    have hinit : ∀ e : Fin 1 → ℝ, Fin.init (Fin.append p e) = p := fun e ↦
      funext fun i ↦ Fin.append_left p e i
    have hlast : ∀ e : Fin 1 → ℝ, Fin.append p e (Fin.last (n + n)) = e 0 := fun e ↦
      Fin.append_right p e 0
    simp only [Set.mem_ofPred_eq, Set.mem_union, hinit, hlast,
      Manifold.mem_tangentConeAt_iff_forall_pos]
    constructor
    · intro h ε hε
      rcases h (fun _ ↦ ε) with hle | hex
      · linarith
      · exact hex
    · intro h e
      by_cases hpos : 0 < e 0
      · exact Or.inr (h (e 0) hpos)
      · exact Or.inl (not_lt.mp hpos)
  have hM_left : D.IsDefinable {p : Fin (n + n) → ℝ |
      WithLp.toLp 2 (Real.OMinimalStructure.splitLeft p) ∈ M} :=
    (Real.OMinimalStructure.isDefinableEuclidean_iff.mp hM_def).preimage_splitLeft
  rw [Real.OMinimalStructure.isDefinableEuclidean_iff]
  refine (hM_left.inter hCone).of_eq (Set.ext fun p ↦ ?_)
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine and_congr_right fun hy ↦ ?_
  rw [Manifold.tangentConeAt_eq_euclideanTangentSubspace hsM hM hy]
  rfl

/-! ### Uniform Tangent-Subspace Semigap Minorant -/

private lemma subspaceSemigap_le_iff_exists_norm_le {n : ℕ}
    {P Q : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {c : ℝ} (hc : 0 ≤ c) :
    Manifold.subspaceSemigap P Q ≤ c ↔
      ∀ a ∈ P, ‖a‖ = 1 → ∃ b ∈ Q, ‖a - b‖ ≤ c := by
  rw [Manifold.subspaceSemigap_le_iff hc]
  constructor
  · intro h a haP ha1
    refine ⟨Q.starProjection a, Q.starProjection_apply_mem a, ?_⟩
    rw [Manifold.norm_sub_starProjection_eq_infDist]
    exact h a haP ha1
  · intro h a haP ha1
    obtain ⟨b, hbQ, hle⟩ := h a haP ha1
    exact (Metric.infDist_le_dist_of_mem hbQ).trans (by simpa only [dist_eq_norm] using hle)

/-- Given a closed `D`-definable `C^{sM}` (`1 ≤ sM`) embedded submanifold `M ⊆ ℝ^n`, a positive
continuous `D`-definable function `η ∈ 𝒟⁺(M)`, and a radius `C : ℝ`, there exists `δ ∈ 𝒟⁺(ℝ^n)`
with `δ < 1` such that whenever `y₁ ∈ M`, `‖y₁ - z‖ ≤ C`, `y₂ ∈ M`, and `‖y₂ - y₁‖ < 2 * δ z`,
the tangent semigap satisfies `Manifold.subspaceSemigap (T_{y₂} M) (T_{y₁} M) ≤ η y₁`. -/
theorem exists_tangent_semigap_minorant {D : Real.OMinimalStructure} {n d : ℕ} {sM : ℕ∞ω}
    (hsM : 1 ≤ sM) {M : Set (EuclideanSpace ℝ (Fin n))}
    (hM_closed : IsClosed M) (hM_def : D.IsDefinableEuclidean M)
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) sM d M)
    {η : EuclideanSpace ℝ (Fin n) → ℝ} (hη : D.IsPosDefinableContOn M η) (C : ℝ) :
    ∃ δ : EuclideanSpace ℝ (Fin n) → ℝ,
      D.IsPosDefinableContOn Set.univ δ ∧
      (∀ z, δ z < 1) ∧
      ∀ z, ∀ y₁ ∈ M, ‖y₁ - z‖ ≤ C →
        ∀ y₂ ∈ M, ‖y₂ - y₁‖ < 2 * δ z →
          Manifold.subspaceSemigap
            (Manifold.euclideanTangentSubspace M y₂)
            (Manifold.euclideanTangentSubspace M y₁) ≤ η y₁ := by
  classical
  let TanSet : Set (EuclideanSpace ℝ (Fin (n + n))) :=
    {p | WithLp.toLp 2 (Real.OMinimalStructure.splitLeft p.ofLp) ∈ M ∧
      WithLp.toLp 2 (Real.OMinimalStructure.splitRight p.ofLp) ∈
        Manifold.euclideanTangentSubspace M
          (WithLp.toLp 2 (Real.OMinimalStructure.splitLeft p.ofLp))}
  have hTan_def : D.IsDefinableEuclidean TanSet := isDefinableEuclidean_tangentGraph hsM hM_def hM
  let G : Set (Fin (n + 1) → ℝ) := {u |
    WithLp.toLp 2 (Fin.init u) ∈ M ∧ 1 ≤ u (Fin.last n) ∧
      ∀ y₂ : EuclideanSpace ℝ (Fin n), y₂ ∈ M →
        u (Fin.last n) * ‖y₂ - WithLp.toLp 2 (Fin.init u)‖ < 1 →
        Manifold.subspaceSemigap
          (Manifold.euclideanTangentSubspace M y₂)
          (Manifold.euclideanTangentSubspace M (WithLp.toLp 2 (Fin.init u))) ≤
            η (WithLp.toLp 2 (Fin.init u))}
  have hG_def : D.IsDefinable G := by
    let U_b := Real.OMinimalStructure.IsDefinableEuclidean.univ D (((n + 1) + (n + n)) + n)
    let y₁B : EuclideanSpace ℝ (Fin (((n + 1) + (n + n)) + n)) → EuclideanSpace ℝ (Fin n) :=
      fun w ↦ WithLp.toLp 2 (Fin.init (Real.OMinimalStructure.splitLeft
        (Real.OMinimalStructure.splitLeft w.ofLp)))
    let aB : EuclideanSpace ℝ (Fin (((n + 1) + (n + n)) + n)) → EuclideanSpace ℝ (Fin n) :=
      fun w ↦ WithLp.toLp 2 (Real.OMinimalStructure.splitRight (Real.OMinimalStructure.splitRight
        (Real.OMinimalStructure.splitLeft w.ofLp)))
    let bB : EuclideanSpace ℝ (Fin (((n + 1) + (n + n)) + n)) → EuclideanSpace ℝ (Fin n) :=
      fun w ↦ WithLp.toLp 2 (Real.OMinimalStructure.splitRight w.ofLp)
    have hy₁B : D.IsDefinableEuclideanMap Set.univ y₁B :=
      Real.OMinimalStructure.IsDefinableEuclideanMap.of_coord U_b fun i ↦
        (Real.OMinimalStructure.IsDefinableEuclideanFun.coord U_b
          (Fin.castAdd n (Fin.castAdd (n + n) i.castSucc))).congr fun _ _ ↦ rfl
    have haB : D.IsDefinableEuclideanMap Set.univ aB :=
      Real.OMinimalStructure.IsDefinableEuclideanMap.of_coord U_b fun i ↦
        (Real.OMinimalStructure.IsDefinableEuclideanFun.coord U_b
          (Fin.castAdd n (Fin.natAdd (n + 1) (Fin.natAdd n i)))).congr fun _ _ ↦ rfl
    have hbB : D.IsDefinableEuclideanMap Set.univ bB :=
      Real.OMinimalStructure.IsDefinableEuclideanMap.of_coord U_b fun i ↦
        (Real.OMinimalStructure.IsDefinableEuclideanFun.coord U_b
          (Fin.natAdd ((n + 1) + (n + n)) i)).congr fun _ _ ↦ rfl
    let pair₁ : EuclideanSpace ℝ (Fin (((n + 1) + (n + n)) + n)) →
        EuclideanSpace ℝ (Fin (n + n)) :=
      fun w ↦ WithLp.toLp 2 (Fin.append (y₁B w).ofLp (bB w).ofLp)
    have hpair₁ : D.IsDefinableEuclideanMap Set.univ pair₁ :=
      Real.OMinimalStructure.IsDefinableEuclideanMap.of_coord U_b fun k ↦
        Fin.addCases
          (fun i ↦ (Real.OMinimalStructure.IsDefinableEuclideanFun.coord U_b
            (Fin.castAdd n (Fin.castAdd (n + n) i.castSucc))).congr fun w _ ↦ by
            change w.ofLp (Fin.castAdd n (Fin.castAdd (n + n) i.castSucc)) =
              (pair₁ w).ofLp (Fin.castAdd n i)
            dsimp only [pair₁, y₁B]
            rw [WithLp.ofLp_toLp, Fin.append_left]
            rfl)
          (fun j ↦ (Real.OMinimalStructure.IsDefinableEuclideanFun.coord U_b
            (Fin.natAdd ((n + 1) + (n + n)) j)).congr fun w _ ↦ by
            dsimp only [pair₁, bB]
            rw [WithLp.ofLp_toLp, Fin.append_right]
            rfl) k
    have hTan₁ : D.IsDefinableEuclidean {w | pair₁ w ∈ TanSet} :=
      (Real.OMinimalStructure.IsDefinableEuclidean.preimage hpair₁ hTan_def).of_eq
        (Set.ext fun w ↦ by simp)
    have hy₁M : D.IsDefinableEuclidean {w | y₁B w ∈ M} :=
      (Real.OMinimalStructure.IsDefinableEuclidean.preimage hy₁B hM_def).of_eq
        (Set.ext fun w ↦ by simp)
    have hnorm_le : D.IsDefinableEuclidean {w | y₁B w ∈ M ∧ ‖aB w - bB w‖ ≤ η (y₁B w)} :=
      (Real.OMinimalStructure.IsDefinableEuclidean.le_fun
        ((haB.mono hy₁M (Set.subset_univ _)).sub (hbB.mono hy₁M (Set.subset_univ _))).norm
        (hη.isDefinableEuclideanFun.comp (hy₁B.mono hy₁M (Set.subset_univ _))
          fun _ hw ↦ hw)).of_eq (Set.ext fun w ↦ by simp)
    have hS_ex : D.IsDefinable {v : Fin ((n + 1) + (n + n)) → ℝ |
        ∃ b : EuclideanSpace ℝ (Fin n),
          WithLp.toLp 2 (Fin.init (Real.OMinimalStructure.splitLeft v)) ∈ M ∧
          b ∈ Manifold.euclideanTangentSubspace M
            (WithLp.toLp 2 (Fin.init (Real.OMinimalStructure.splitLeft v))) ∧
          ‖WithLp.toLp 2 (Real.OMinimalStructure.splitRight
              (Real.OMinimalStructure.splitRight v)) - b‖ ≤
            η (WithLp.toLp 2 (Fin.init (Real.OMinimalStructure.splitLeft v)))} := by
      refine ((Real.OMinimalStructure.isDefinableEuclidean_iff.mp
        (hTan₁.inter hnorm_le)).exists_append).of_eq (Set.ext fun v ↦ ?_)
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, TanSet, pair₁, y₁B, aB,
        bB, Real.OMinimalStructure.splitLeft_append, Real.OMinimalStructure.splitRight_append]
      constructor
      · rintro ⟨b, ⟨hy1, hbT⟩, _, hle⟩
        exact ⟨WithLp.toLp 2 b, hy1, hbT, by simpa only [WithLp.toLp_ofLp] using hle⟩
      · rintro ⟨b, hy1, hbT, hle⟩
        exact ⟨b.ofLp, ⟨hy1, by simpa only [WithLp.toLp_ofLp] using hbT⟩,
          hy1, by simpa only [WithLp.toLp_ofLp] using hle⟩
    let U_v := Real.OMinimalStructure.IsDefinableEuclidean.univ D ((n + 1) + (n + n))
    let y₁V : EuclideanSpace ℝ (Fin ((n + 1) + (n + n))) → EuclideanSpace ℝ (Fin n) :=
      fun v ↦ WithLp.toLp 2 (Fin.init (Real.OMinimalStructure.splitLeft v.ofLp))
    let sV : EuclideanSpace ℝ (Fin ((n + 1) + (n + n))) → ℝ :=
      fun v ↦ Real.OMinimalStructure.splitLeft v.ofLp (Fin.last n)
    let y₂V : EuclideanSpace ℝ (Fin ((n + 1) + (n + n))) → EuclideanSpace ℝ (Fin n) :=
      fun v ↦ WithLp.toLp 2
        (Real.OMinimalStructure.splitLeft (Real.OMinimalStructure.splitRight v.ofLp))
    let aV : EuclideanSpace ℝ (Fin ((n + 1) + (n + n))) → EuclideanSpace ℝ (Fin n) :=
      fun v ↦ WithLp.toLp 2
        (Real.OMinimalStructure.splitRight (Real.OMinimalStructure.splitRight v.ofLp))
    have hy₁V : D.IsDefinableEuclideanMap Set.univ y₁V :=
      Real.OMinimalStructure.IsDefinableEuclideanMap.of_coord U_v fun i ↦
        (Real.OMinimalStructure.IsDefinableEuclideanFun.coord U_v
          (Fin.castAdd (n + n) i.castSucc)).congr fun _ _ ↦ rfl
    have hsV : D.IsDefinableEuclideanFun Set.univ sV :=
      Real.OMinimalStructure.IsDefinableEuclideanFun.coord U_v (Fin.castAdd (n + n) (Fin.last n))
    have hy₂V : D.IsDefinableEuclideanMap Set.univ y₂V :=
      Real.OMinimalStructure.IsDefinableEuclideanMap.of_coord U_v fun i ↦
        (Real.OMinimalStructure.IsDefinableEuclideanFun.coord U_v
          (Fin.natAdd (n + 1) (Fin.castAdd n i))).congr fun _ _ ↦ rfl
    have haV : D.IsDefinableEuclideanMap Set.univ aV :=
      Real.OMinimalStructure.IsDefinableEuclideanMap.of_coord U_v fun i ↦
        (Real.OMinimalStructure.IsDefinableEuclideanFun.coord U_v
          (Fin.natAdd (n + 1) (Fin.natAdd n i))).congr fun _ _ ↦ rfl
    let pair₂ : EuclideanSpace ℝ (Fin ((n + 1) + (n + n))) → EuclideanSpace ℝ (Fin (n + n)) :=
      fun v ↦ WithLp.toLp 2 (Fin.append (y₂V v).ofLp (aV v).ofLp)
    have hpair₂ : D.IsDefinableEuclideanMap Set.univ pair₂ :=
      Real.OMinimalStructure.IsDefinableEuclideanMap.of_coord U_v fun k ↦
        Fin.addCases
          (fun i ↦ (Real.OMinimalStructure.IsDefinableEuclideanFun.coord U_v
            (Fin.natAdd (n + 1) (Fin.castAdd n i))).congr fun v _ ↦ by
            change v.ofLp (Fin.natAdd (n + 1) (Fin.castAdd n i)) =
              (pair₂ v).ofLp (Fin.castAdd n i)
            dsimp only [pair₂, y₂V]
            rw [WithLp.ofLp_toLp, Fin.append_left]
            rfl)
          (fun j ↦ (Real.OMinimalStructure.IsDefinableEuclideanFun.coord U_v
            (Fin.natAdd (n + 1) (Fin.natAdd n j))).congr fun v _ ↦ by
            dsimp only [pair₂, aV]
            rw [WithLp.ofLp_toLp, Fin.append_right]
            rfl) k
    have hCond : D.IsDefinableEuclidean {v : EuclideanSpace ℝ (Fin ((n + 1) + (n + n))) |
        y₂V v ∈ M ∧ sV v * ‖y₂V v - y₁V v‖ < 1 ∧ pair₂ v ∈ TanSet ∧ ‖aV v‖ = 1} := by
      have hc1 : D.IsDefinableEuclidean {v | y₂V v ∈ M} :=
        (Real.OMinimalStructure.IsDefinableEuclidean.preimage hy₂V hM_def).of_eq
          (Set.ext fun _ ↦ by simp)
      have hc2 : D.IsDefinableEuclidean {v | sV v * ‖y₂V v - y₁V v‖ < 1} :=
        (Real.OMinimalStructure.IsDefinableEuclidean.lt_fun
          (hsV.mul (hy₂V.sub hy₁V).norm)
          (Real.OMinimalStructure.IsDefinableEuclideanFun.const U_v 1)).of_eq
            (Set.ext fun _ ↦ by simp)
      have hc3 : D.IsDefinableEuclidean {v | pair₂ v ∈ TanSet} :=
        (Real.OMinimalStructure.IsDefinableEuclidean.preimage hpair₂ hTan_def).of_eq
          (Set.ext fun _ ↦ by simp)
      have hc4 : D.IsDefinableEuclidean {v | ‖aV v‖ = 1} :=
        (Real.OMinimalStructure.IsDefinableEuclidean.eq_fun haV.norm
          (Real.OMinimalStructure.IsDefinableEuclideanFun.const U_v 1)).of_eq
            (Set.ext fun _ ↦ by simp)
      exact hc1.inter (hc2.inter (hc3.inter hc4))
    have hAll := ((Real.OMinimalStructure.isDefinableEuclidean_iff.mp hCond).compl.union
      hS_ex).forall_append
    have hMu : D.IsDefinable {u : Fin (n + 1) → ℝ | WithLp.toLp 2 (Fin.init u) ∈ M} :=
      (Real.OMinimalStructure.isDefinableEuclidean_iff.mp hM_def).preimage_coord Fin.castSucc
    have hs1 : D.IsDefinable {u : Fin (n + 1) → ℝ | 1 ≤ u (Fin.last n)} :=
      Real.OMinimalStructure.IsDefinable.const_le_coord D 1 (Fin.last n)
    refine (hMu.inter (hs1.inter hAll)).of_eq (Set.ext fun u ↦ ?_)
    simp only [G, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union,
      Set.mem_compl_iff, y₁V, sV, y₂V, aV, pair₂, TanSet,
      Real.OMinimalStructure.splitLeft_append, Real.OMinimalStructure.splitRight_append]
    refine and_congr_right fun huM ↦ and_congr_right fun _ ↦ ?_
    constructor
    · intro h y₂ hy₂ hlt
      refine (subspaceSemigap_le_iff_exists_norm_le (hη.nonneg huM)).2 fun a haT ha1 ↦ ?_
      have hspec := h (Fin.append y₂.ofLp a.ofLp)
      have hy₂_ap : WithLp.toLp 2 (Real.OMinimalStructure.splitLeft (Fin.append y₂.ofLp a.ofLp)) =
          y₂ := by
        rw [Real.OMinimalStructure.splitLeft_append, WithLp.toLp_ofLp]
      have ha_ap : WithLp.toLp 2 (Real.OMinimalStructure.splitRight (Fin.append y₂.ofLp a.ofLp)) =
          a := by
        rw [Real.OMinimalStructure.splitRight_append, WithLp.toLp_ofLp]
      simp only [hy₂_ap, ha_ap] at hspec
      rcases hspec with hnot | ⟨b, _, hbT, hle⟩
      · exact absurd ⟨hy₂, hlt, ⟨hy₂, haT⟩, ha1⟩ hnot
      · exact ⟨b, hbT, hle⟩
    · intro h r
      by_cases hcond :
          WithLp.toLp 2 (Real.OMinimalStructure.splitLeft r) ∈ M ∧
          u (Fin.last n) * ‖WithLp.toLp 2 (Real.OMinimalStructure.splitLeft r) -
            WithLp.toLp 2 (Fin.init u)‖ < 1 ∧
          (WithLp.toLp 2 (Real.OMinimalStructure.splitLeft r) ∈ M ∧
            WithLp.toLp 2 (Real.OMinimalStructure.splitRight r) ∈
              Manifold.euclideanTangentSubspace M
                (WithLp.toLp 2 (Real.OMinimalStructure.splitLeft r))) ∧
          ‖WithLp.toLp 2 (Real.OMinimalStructure.splitRight r)‖ = 1
      · obtain ⟨b, hbT, hle⟩ :=
          (subspaceSemigap_le_iff_exists_norm_le (hη.nonneg huM)).1
            (h _ hcond.1 hcond.2.1) _ hcond.2.2.1.2 hcond.2.2.2
        exact Or.inr ⟨b, huM, hbT, hle⟩
      · exact Or.inl hcond
  have hfib_loc : ∀ y₀ ∈ M, ∃ r₀ > 0, ∃ M₀ ≥ (1 : ℝ),
      ∀ y₁ ∈ M, ‖y₁ - y₀‖ < r₀ →
        (∃ s : ℝ, Fin.snoc y₁.ofLp s ∈ G) ∧
        BddBelow {s : ℝ | Fin.snoc y₁.ofLp s ∈ G} ∧
        (∀ s, Fin.snoc y₁.ofLp s ∈ G → 1 ≤ s) ∧
        Fin.snoc y₁.ofLp M₀ ∈ G := by
    intro y₀ hy₀M
    obtain ⟨ρη, hρη_pos, hρη⟩ := Metric.continuousWithinAt_iff.mp
      (hη.continuousOn y₀ hy₀M) (η y₀ / 2) (half_pos (hη.pos hy₀M))
    obtain ⟨ρt, hρt_pos, hρt⟩ := Manifold.exists_pos_forall_mem_ball_subspaceSemigap_lt
      hsM hM hy₀M (η := η y₀ / 4) (by linarith [hη.pos hy₀M])
    let r₀ : ℝ := min (ρη / 2) (ρt / 2)
    have hr₀_pos : 0 < r₀ := lt_min (by positivity) (by positivity)
    let M₀ : ℝ := max 1 (1 / r₀)
    refine ⟨r₀, hr₀_pos, M₀, le_max_left 1 (1 / r₀), fun y₁ hy₁M hy₁y₀ ↦ ?_⟩
    have hM₀_mem : Fin.snoc y₁.ofLp M₀ ∈ G := by
      simp only [G, Set.mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last,
        WithLp.toLp_ofLp]
      refine ⟨hy₁M, le_max_left 1 (1 / r₀), fun y₂ hy₂M hmul ↦ ?_⟩
      have hy₂y₁ : ‖y₂ - y₁‖ < r₀ := by
        have hlt1 : (1 / r₀) * ‖y₂ - y₁‖ < 1 :=
          (mul_le_mul_of_nonneg_right (le_max_right 1 (1 / r₀)) (norm_nonneg _)).trans_lt hmul
        rwa [one_div_mul_eq_div, div_lt_one hr₀_pos] at hlt1
      have hy₁_ρt : ‖y₁ - y₀‖ < ρt := hy₁y₀.trans_le ((min_le_right _ _).trans (by linarith))
      have hy₂_ρt : ‖y₂ - y₀‖ < ρt := by
        have htri : ‖y₂ - y₀‖ ≤ ‖y₂ - y₁‖ + ‖y₁ - y₀‖ := by
          simpa only [sub_add_sub_cancel] using norm_add_le (y₂ - y₁) (y₁ - y₀)
        have : r₀ ≤ ρt / 2 := min_le_right _ _
        linarith
      have hgap20 := (hρt y₂ hy₂M hy₂_ρt).1
      have hgap01 := (hρt y₁ hy₁M hy₁_ρt).2
      have htri_gap := Manifold.subspaceSemigap_triangle
        (Manifold.euclideanTangentSubspace M y₂)
        (Manifold.euclideanTangentSubspace M y₀)
        (Manifold.euclideanTangentSubspace M y₁)
      have hη_lower : η y₀ / 2 < η y₁ := by
        have hd : dist y₁ y₀ < ρη := by
          rw [dist_eq_norm]
          exact hy₁y₀.trans_le ((min_le_left _ _).trans (by linarith))
        have hdist := hρη hy₁M hd
        rw [Real.dist_eq, abs_lt] at hdist
        linarith
      linarith
    exact ⟨⟨M₀, hM₀_mem⟩, ⟨1, fun s hs ↦ by simpa only [Fin.snoc_last] using hs.2.1⟩,
      fun s hs ↦ by simpa only [Fin.snoc_last] using hs.2.1, hM₀_mem⟩
  let μFun : EuclideanSpace ℝ (Fin n) → ℝ := fun y₁ ↦ sInf {s : ℝ | Fin.snoc y₁.ofLp s ∈ G}
  have hμ_def : D.IsDefinableEuclideanFun M μFun := by
    rw [Real.OMinimalStructure.isDefinableEuclideanFun_iff]
    refine (Real.OMinimalStructure.IsDefinableFun.sInf_snoc
      (Real.OMinimalStructure.isDefinableEuclidean_iff.mp hM_def) hG_def ?_ ?_).congr
      fun _ _ ↦ rfl
    · intro x hx
      obtain ⟨r₀, hr₀, _, _, h⟩ := hfib_loc (WithLp.toLp 2 x) hx
      obtain ⟨⟨s, hs⟩, _, _, _⟩ := h (WithLp.toLp 2 x) hx (by simpa using hr₀)
      exact ⟨s, by simpa using hs⟩
    · intro x hx
      obtain ⟨r₀, hr₀, _, _, h⟩ := hfib_loc (WithLp.toLp 2 x) hx
      obtain ⟨_, hbdd, _, _⟩ := h (WithLp.toLp 2 x) hx (by simpa using hr₀)
      exact hbdd
  let f_ctrl : EuclideanSpace ℝ (Fin n) → ℝ := fun y₁ ↦ (μFun y₁ + 1)⁻¹ / 2
  have hf_ctrl_def : D.IsDefinableEuclideanFun M f_ctrl :=
    ((hμ_def.add (Real.OMinimalStructure.IsDefinableEuclideanFun.const hM_def 1)).inv
      fun y₁ hy₁ ↦ by
        obtain ⟨r₀, hr₀, _, _, h⟩ := hfib_loc y₁ hy₁
        obtain ⟨hne, _, h1, _⟩ := h y₁ hy₁ (by simpa using hr₀)
        have hge1 : 1 ≤ μFun y₁ := le_csInf hne h1
        linarith).div
      (Real.OMinimalStructure.IsDefinableEuclideanFun.const hM_def 2) fun _ _ ↦ by norm_num
  have hf_ctrl_loc : ∀ y₀ ∈ M, ∃ r₀ > 0, ∃ c > 0, ∀ y₁ ∈ M, ‖y₁ - y₀‖ < r₀ → c ≤ f_ctrl y₁ := by
    intro y₀ hy₀M
    obtain ⟨r₀, hr₀, M₀, hM₀_ge1, hloc⟩ := hfib_loc y₀ hy₀M
    refine ⟨r₀, hr₀, (M₀ + 1)⁻¹ / 2, by positivity, fun y₁ hy₁M hy₁y₀ ↦ ?_⟩
    obtain ⟨hne, hbdd, h1, hM₀_mem⟩ := hloc y₁ hy₁M hy₁y₀
    have hμ_le : μFun y₁ ≤ M₀ := csInf_le hbdd hM₀_mem
    have hμ1_pos : 0 < μFun y₁ + 1 := by
      have hge1 : 1 ≤ μFun y₁ := le_csInf hne h1
      linarith
    have hinv : (M₀ + 1)⁻¹ ≤ (μFun y₁ + 1)⁻¹ := inv_anti₀ hμ1_pos (by linarith)
    dsimp only [f_ctrl]
    linarith
  obtain ⟨δ, hδ, hδ_lt1, _, hδ_lt⟩ := exists_posDefinableContOn_univ_lt_on_closedBall
    hM_closed hM_def hf_ctrl_def hf_ctrl_loc C
  refine ⟨δ, hδ, hδ_lt1, fun z y₁ hy₁ hdist y₂ hy₂ hy₂y₁ ↦ ?_⟩
  have hlt := hδ_lt z y₁ hy₁ hdist
  have htwo_lt : 2 * δ z < (μFun y₁ + 1)⁻¹ := by
    dsimp only [f_ctrl] at hlt
    linarith
  obtain ⟨r₀, hr₀, _, _, h⟩ := hfib_loc y₁ hy₁
  obtain ⟨hne, hbdd, _, _⟩ := h y₁ hy₁ (by simpa using hr₀)
  have hμ_lt : sInf {s : ℝ | Fin.snoc y₁.ofLp s ∈ G} < μFun y₁ + 1 := by
    change μFun y₁ < μFun y₁ + 1
    linarith
  obtain ⟨s, hsG, hs_lt⟩ := (csInf_lt_iff hbdd hne).mp hμ_lt
  have hs_pos : 0 < s :=
    lt_of_lt_of_le zero_lt_one (by simpa only [Fin.snoc_last] using hsG.2.1)
  have hmul_lt : s * ‖y₂ - y₁‖ < 1 := by
    have hnorm_lt : ‖y₂ - y₁‖ < (μFun y₁ + 1)⁻¹ := hy₂y₁.trans htwo_lt
    have hge1 : 1 ≤ μFun y₁ :=
      le_csInf hne fun s' hs' ↦ by simpa only [Fin.snoc_last] using hs'.2.1
    calc
      s * ‖y₂ - y₁‖ < (μFun y₁ + 1) * (μFun y₁ + 1)⁻¹ := by
        by_cases hy0 : ‖y₂ - y₁‖ = 0
        · rw [hy0, mul_zero]
          positivity
        · exact mul_lt_mul'' hs_lt hnorm_lt hs_pos.le (norm_nonneg _)
      _ = 1 := mul_inv_cancel₀ (by linarith)
  simp only [G, Set.mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last,
    WithLp.toLp_ofLp] at hsG
  exact hsG.2.2 y₂ hy₂ hmul_lt

end Papers.arxiv_2403_03164
