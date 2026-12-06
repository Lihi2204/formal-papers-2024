module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timur Oikhberg, Mary Angelica Tursi,
   "Lattice renormings of $C_0(X)$ spaces", arXiv:2405.11148 (v1), https://arxiv.org/abs/2405.11148.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11148.CombinatorialErrata
public import Mathlib.Topology.Instances.AddCircle.Real

import PaperLib.Dynamics.Circle.OrderCocycle
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Section 4 Comparison and `(p, q, ε)`-Exceptional Counterexample

Compiling genuine-carrier counterexample inside `Papers.arxiv_2405_11148` on a compact Polish
metric space satisfying **all** standing Section 3–4 hypotheses (`IsClosed G` in SOT,
`IsLocallyEquicontinuous`, nowhere-dense `G`-orbits, countable SOT-dense `G' ≤ G`, dense sequence
`t₀ : ℕ → X` with pairwise disjoint `ptOrbitClosure G (t₀ p)`, `1 < C ≤ 11 / 10`, strictly
decreasing `lam` in `(1, C)` tending to `1`, and `IsCombinatorialMap G G' t₀ C lam L b c`) for the
strengthened `hno` exclusion in `\label{l:pq-exceptional}` (2) and `\label{l:comparison}`
(`arXiv:2405.11148v1`, Sec. 4, L1267 & L1495; `README.md#formalization-notes` #6).

## Source correspondence

- `\label{l:pq-exceptional}` (2) (`arXiv:2405.11148v1`, Sec. 4, L1267, L1273) &
  `\label{l:comparison}` (L1495): `TorusSheetPoint`, `torusSheetHomeo`, `torusSheetHom`,
  `torusSheetGroup`, `ratTorusHom`, `exists_counterexample_printed_pqe_and_comparison`.

## Formalization Notes

Documents and proves the counterexample for item #6 of `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2405_11148

open Filter Metric Set TopologicalSpace UniformSpace
open scoped SheetThree Topology Uniformity ZeroAtInfty ZeroAtInftyContinuousMap

section PQEAndComparisonCounterexample

/-- Compact Polish metric space `SheetThree × UnitAddCircle × unitInterval` supporting the torus
action `(α, β, α + β)` on sheets `0, 1, 2`. -/
abbrev TorusSheetPoint : Type := SheetThree × UnitAddCircle × unitInterval

local instance instCompactTorusSheet : CompactSpace TorusSheetPoint := inferInstance

local instance instPolishTorusSheet : PolishSpace TorusSheetPoint := by
  have : PolishSpace unitInterval := (isClosed_Icc : IsClosed (unitInterval : Set ℝ)).polishSpace
  infer_instance

/-- Homeomorphism of `TorusSheetPoint` for `(α, β) : UnitAddCircle × UnitAddCircle`:
- sheet `0`: `(0, z, y) ↦ (0, z + α, y)`;
- sheet `1`: `(1, z, y) ↦ (1, z + β, y)`;
- sheet `2`: `(2, z, y) ↦ (2, z + α + β, y)`. -/
noncomputable def torusSheetHomeo (α β : UnitAddCircle) :
    TorusSheetPoint ≃ₜ TorusSheetPoint where
  toFun p :=
    (p.1,
      p.2.1 + if (p.1 : ℝ) = 0 then α else if (p.1 : ℝ) = 1 then β else α + β,
      p.2.2)
  invFun p :=
    (p.1,
      p.2.1 - if (p.1 : ℝ) = 0 then α else if (p.1 : ℝ) = 1 then β else α + β,
      p.2.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by
    refine continuous_fst.prodMk (Continuous.prodMk ?_ (continuous_snd.comp continuous_snd))
    refine continuous_iff_continuousAt.mpr fun p ↦ ?_
    have hopen : IsOpen ({q : TorusSheetPoint | q.1 = p.1}) :=
      (isOpen_sheetThree_singleton p.1).preimage continuous_fst
    let c : UnitAddCircle :=
      if (p.1 : ℝ) = 0 then α else if (p.1 : ℝ) = 1 then β else α + β
    refine ContinuousAt.congr_of_eventuallyEq
      ((continuous_fst.comp continuous_snd).add (continuous_const (y := c))).continuousAt
      (Filter.eventually_of_mem (hopen.mem_nhds rfl) fun q (hq : q.1 = p.1) ↦ ?_)
    simp [c, hq]
  continuous_invFun := by
    refine continuous_fst.prodMk (Continuous.prodMk ?_ (continuous_snd.comp continuous_snd))
    refine continuous_iff_continuousAt.mpr fun p ↦ ?_
    have hopen : IsOpen ({q : TorusSheetPoint | q.1 = p.1}) :=
      (isOpen_sheetThree_singleton p.1).preimage continuous_fst
    let c : UnitAddCircle :=
      if (p.1 : ℝ) = 0 then α else if (p.1 : ℝ) = 1 then β else α + β
    refine ContinuousAt.congr_of_eventuallyEq
      ((continuous_fst.comp continuous_snd).sub (continuous_const (y := c))).continuousAt
      (Filter.eventually_of_mem (hopen.mem_nhds rfl) fun q (hq : q.1 = p.1) ↦ ?_)
    simp [c, hq]

private lemma torusSheetHomeo_apply (α β : UnitAddCircle) (p : TorusSheetPoint) :
    torusSheetHomeo α β p =
      (p.1,
        p.2.1 + if (p.1 : ℝ) = 0 then α else if (p.1 : ℝ) = 1 then β else α + β,
        p.2.2) := rfl

private lemma torusSheetHomeo_zero :
    torusSheetHomeo 0 0 = Homeomorph.refl TorusSheetPoint := by
  ext ⟨⟨j, hj⟩, z, y⟩
  · rfl
  · simp [torusSheetHomeo_apply]
  · rfl

private lemma torusSheetHomeo_add (α₁ β₁ α₂ β₂ : UnitAddCircle) :
    torusSheetHomeo (α₁ + α₂) (β₁ + β₂) =
      (torusSheetHomeo α₁ β₁).trans (torusSheetHomeo α₂ β₂) := by
  ext ⟨⟨j, hj⟩, z, y⟩
  · rfl
  · change z + (if j = 0 then α₁ + α₂ else if j = 1 then β₁ + β₂ else (α₁ + α₂) + (β₁ + β₂)) =
      (z + (if j = 0 then α₁ else if j = 1 then β₁ else α₁ + β₁)) +
        (if j = 0 then α₂ else if j = 1 then β₂ else α₂ + β₂)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hj
    rcases hj with rfl | rfl | rfl
    · simp only [↓reduceIte, add_assoc]
    · simp only [show ((1 : ℝ) = 0 ↔ False) by norm_num, ↓reduceIte, add_assoc]
    · simp only [show ((2 : ℝ) = 0 ↔ False) by norm_num,
        show ((2 : ℝ) = 1 ↔ False) by norm_num, ↓reduceIte]
      abel
  · rfl

private lemma torusSheetHomeo_dist_eq_of_fst_eq (α β : UnitAddCircle)
    {p q : TorusSheetPoint} (h : p.1 = q.1) :
    dist (torusSheetHomeo α β p) (torusSheetHomeo α β q) = dist p q := by
  rcases p with ⟨⟨j₁, hj₁⟩, z₁, y₁⟩; rcases q with ⟨⟨j₂, hj₂⟩, z₂, y₂⟩
  obtain rfl : j₁ = j₂ := Subtype.ext_iff.mp h
  simp only [torusSheetHomeo_apply, Prod.dist_eq, dist_add_right]

private lemma dist_torusSheetHomeo_le (α₁ β₁ α₂ β₂ : UnitAddCircle) (p : TorusSheetPoint) :
    dist (torusSheetHomeo α₁ β₁ p) (torusSheetHomeo α₂ β₂ p) ≤ dist α₁ α₂ + dist β₁ β₂ := by
  rcases p with ⟨⟨j, hj⟩, z, y⟩
  simp only [torusSheetHomeo_apply, Prod.dist_eq, dist_self, max_le_iff,
    add_nonneg dist_nonneg dist_nonneg, true_and, and_true]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hj
  rcases hj with rfl | rfl | rfl
  · simp only [↓reduceIte, dist_add_left]
    linarith [dist_nonneg (x := β₁) (y := β₂)]
  · simp only [one_ne_zero, ↓reduceIte, dist_add_left]
    linarith [dist_nonneg (x := α₁) (y := α₂)]
  · simp only [show ((2 : ℝ) = 0 ↔ False) by norm_num, show ((2 : ℝ) = 1 ↔ False) by norm_num,
      ↓reduceIte, dist_add_left]
    exact dist_add_add_le α₁ β₁ α₂ β₂

/-- Continuous group homomorphism
`Multiplicative (UnitAddCircle × UnitAddCircle) →ₜ* LatticeIsometry C₀(TorusSheetPoint, ℝ)`. -/
noncomputable def torusSheetHom :
    Multiplicative (UnitAddCircle × UnitAddCircle) →ₜ* LatticeIsometry C₀(TorusSheetPoint, ℝ) where
  toFun p := compHomeomorphLatticeIsometry (torusSheetHomeo p.toAdd.1 p.toAdd.2)
  map_one' := by ext f p; simp [torusSheetHomeo_zero]
  map_mul' a b := by
    ext f p
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, LatticeIsometry.mul_apply,
      compHomeomorphLatticeIsometry_apply]
    have hcomp : torusSheetHomeo (a.toAdd.1 + b.toAdd.1) (a.toAdd.2 + b.toAdd.2) p =
        torusSheetHomeo b.toAdd.1 b.toAdd.2 (torusSheetHomeo a.toAdd.1 a.toAdd.2 p) := by
      rw [torusSheetHomeo_add]; rfl
    rw [hcomp]
  continuous_toFun := by
    rw [LatticeIsometry.continuous_iff_forall_continuous_eval]
    intro f; rw [Metric.continuous_iff]; intro p₀ ε hε
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp
      (ZeroAtInftyContinuousMap.uniformContinuous f) (ε / 2) (half_pos hε)
    refine ⟨δ / 2, half_pos hδ, fun p hp ↦ ?_⟩
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ((ZeroAtInftyContinuousMap.norm_le (half_pos hε).le).mpr fun x ↦ ?_)
      (half_lt_self hε)
    have hpt : dist (torusSheetHomeo p.toAdd.1 p.toAdd.2 x)
        (torusSheetHomeo p₀.toAdd.1 p₀.toAdd.2 x) < δ := by
      have hp' : dist p.toAdd p₀.toAdd < δ / 2 := hp
      have h1 : dist p.toAdd.1 p₀.toAdd.1 < δ / 2 := (le_max_left _ _).trans_lt hp'
      have h2 : dist p.toAdd.2 p₀.toAdd.2 < δ / 2 := (le_max_right _ _).trans_lt hp'
      exact (dist_torusSheetHomeo_le p.toAdd.1 p.toAdd.2 p₀.toAdd.1 p₀.toAdd.2 x).trans_lt
        (by linarith)
    simpa only [sub_apply, compHomeomorphLatticeIsometry_apply, Real.norm_eq_abs,
      ← Real.dist_eq] using (huc hpt).le

private lemma torusSheetHom_apply
    (p : Multiplicative (UnitAddCircle × UnitAddCircle)) :
    torusSheetHom p = compHomeomorphLatticeIsometry (torusSheetHomeo p.toAdd.1 p.toAdd.2) := rfl

/-- Compact SOT-closed subgroup `G ≤ LatticeIsometry C₀(TorusSheetPoint, ℝ)` generated by
`torusSheetHom`. -/
noncomputable def torusSheetGroup : Subgroup (LatticeIsometry C₀(TorusSheetPoint, ℝ)) :=
  torusSheetHom.range

private lemma isCompact_torusSheetGroup :
    IsCompact (torusSheetGroup : Set (LatticeIsometry C₀(TorusSheetPoint, ℝ))) := by
  have : CompactSpace (Multiplicative (UnitAddCircle × UnitAddCircle)) := inferInstance
  exact isCompact_range torusSheetHom.continuous

private lemma isClosed_torusSheetGroup :
    IsClosed (torusSheetGroup : Set (LatticeIsometry C₀(TorusSheetPoint, ℝ))) :=
  isCompact_torusSheetGroup.isClosed

private lemma isLocallyEquicontinuous_torusSheetGroup :
    IsLocallyEquicontinuous (fun g : torusSheetGroup ↦
      ((g : LatticeIsometry C₀(TorusSheetPoint, ℝ)).latticeHomeomorph :
        TorusSheetPoint → TorusSheetPoint)) := by
  rw [isLocallyEquicontinuous_iff_metric]
  intro K _ ε hε
  refine ⟨min ε 1, lt_min hε one_pos, fun p _ q _ hpq ⟨_, ab, rfl⟩ ↦ ?_⟩
  have hj : p.1 = q.1 :=
    sheetThree_val_eq ((le_max_left _ _).trans_lt (hpq.trans_le (min_le_right ε 1)))
  change dist ((torusSheetHom ab).latticeHomeomorph p)
    ((torusSheetHom ab).latticeHomeomorph q) < ε
  rw [torusSheetHom_apply, LatticeIsometry.latticeHomeomorph_compHomeomorphLatticeIsometry,
    torusSheetHomeo_dist_eq_of_fst_eq ab.toAdd.1 ab.toAdd.2 hj]
  exact hpq.trans_le (min_le_left ε 1)

private lemma isNowhereDense_torusSheetGroup (x : TorusSheetPoint) :
    IsNowhereDense (Set.range fun g : torusSheetGroup ↦ g.1.latticeHomeomorph x) := by
  have hsub : (Set.range fun g : torusSheetGroup ↦ g.1.latticeHomeomorph x) ⊆
      {q : TorusSheetPoint | q.2.2 = x.2.2} := by
    rintro _ ⟨⟨_, ab, rfl⟩, rfl⟩
    change ((torusSheetHom ab).latticeHomeomorph x).2.2 = x.2.2
    rw [torusSheetHom_apply, LatticeIsometry.latticeHomeomorph_compHomeomorphLatticeIsometry,
      torusSheetHomeo_apply]
  have hclosed : IsClosed {q : TorusSheetPoint | q.2.2 = x.2.2} :=
    isClosed_eq (continuous_snd.comp continuous_snd) continuous_const
  refine IsNowhereDense.mono hsub ?_
  rw [IsNowhereDense, hclosed.closure_eq, interior_eq_empty_iff_dense_compl]
  rintro ⟨j, z, y⟩
  rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨y'', hy''_ne, hy''_d⟩ := unitInterval_exists_near_ne x.2.2 hε
  by_cases hy : y = x.2.2
  · subst hy
    refine ⟨(j, z, y''), hy''_ne, ?_⟩
    simpa [Prod.dist_eq, dist_comm, hε] using hy''_d
  · exact ⟨(j, z, y), hy, by simp [hε]⟩

private lemma orbitClosure_torusSheetGroup_eq {m : ℕ} (u : Fin m → TorusSheetPoint) :
    orbitClosure torusSheetGroup u = Set.range fun g : torusSheetGroup ↦ tupleAct g.1 u := by
  have : CompactSpace torusSheetGroup := isCompact_iff_compactSpace.mp isCompact_torusSheetGroup
  have hcont : Continuous fun g : torusSheetGroup ↦ tupleAct g.1 u := by
    rw [continuous_pi_iff]; intro k
    exact (continuous_latticeHomeomorph_eval (u k)).comp continuous_subtype_val
  exact (isCompact_range hcont).isClosed.closure_eq

/-- Countable rational homomorphism `Multiplicative ℚ →* torusSheetGroup` sending
`q ↦ (q, q * √2)`. -/
noncomputable def ratTorusHom : Multiplicative ℚ →* torusSheetGroup where
  toFun q :=
    ⟨torusSheetHom (Multiplicative.ofAdd (((q.toAdd : ℝ) : UnitAddCircle),
        (((q.toAdd : ℝ) * √2 : ℝ) : UnitAddCircle))),
      ⟨Multiplicative.ofAdd (((q.toAdd : ℝ) : UnitAddCircle),
        (((q.toAdd : ℝ) * √2 : ℝ) : UnitAddCircle)), rfl⟩⟩
  map_one' := by
    apply Subtype.ext
    change torusSheetHom (Multiplicative.ofAdd (((((1 : Multiplicative ℚ).toAdd : ℚ) : ℝ) :
        UnitAddCircle), (((((1 : Multiplicative ℚ).toAdd : ℚ) : ℝ) * √2 : ℝ) : UnitAddCircle))) =
      1
    simp only [toAdd_one, Rat.cast_zero, zero_mul, QuotientAddGroup.mk_zero]
    exact map_one torusSheetHom
  map_mul' a b := by
    apply Subtype.ext
    have hsum : (((a.toAdd + b.toAdd : ℚ) : ℝ) : UnitAddCircle) =
        ((a.toAdd : ℝ) : UnitAddCircle) + ((b.toAdd : ℝ) : UnitAddCircle) := by
      push_cast; rw [QuotientAddGroup.mk_add]
    have hsum2 : ((((a.toAdd + b.toAdd : ℚ) : ℝ) * √2 : ℝ) : UnitAddCircle) =
        (((a.toAdd : ℝ) * √2 : ℝ) : UnitAddCircle) +
          (((b.toAdd : ℝ) * √2 : ℝ) : UnitAddCircle) := by
      push_cast; rw [add_mul, QuotientAddGroup.mk_add]
    have hpair : Multiplicative.ofAdd ((((a.toAdd + b.toAdd : ℚ) : ℝ) : UnitAddCircle),
          ((((a.toAdd + b.toAdd : ℚ) : ℝ) * √2 : ℝ) : UnitAddCircle)) =
        Multiplicative.ofAdd (((a.toAdd : ℝ) : UnitAddCircle),
          (((a.toAdd : ℝ) * √2 : ℝ) : UnitAddCircle)) *
        Multiplicative.ofAdd (((b.toAdd : ℝ) : UnitAddCircle),
          (((b.toAdd : ℝ) * √2 : ℝ) : UnitAddCircle)) := by
      rw [← ofAdd_add, Prod.mk_add_mk, hsum, hsum2]
    change torusSheetHom (Multiplicative.ofAdd
      ((((Multiplicative.toAdd (a * b) : ℚ) : ℝ) : UnitAddCircle),
        (((Multiplicative.toAdd (a * b) : ℚ) : ℝ) * √2 : ℝ))) =
      torusSheetHom _ * torusSheetHom _
    rw [toAdd_mul, hpair, map_mul torusSheetHom]

private lemma denseRange_ratPair :
    DenseRange (fun q : ℚ ↦ (((q : ℝ) : UnitAddCircle), (((q : ℝ) * √2 : ℝ) : UnitAddCircle))) := by
  rw [Metric.denseRange_iff]; rintro ⟨u₀, v₀⟩ ε hε
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective u₀
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective v₀
  have hkr := Metric.denseRange_iff.mp UnitAddCircle.denseRange_zsmul_coe_sqrt_two
    ((v - u * √2 : ℝ) : UnitAddCircle) (ε / 2) (half_pos hε)
  obtain ⟨m, hm⟩ := hkr
  have hr : 0 < min (ε / 2) (ε / (2 * 3)) := lt_min (half_pos hε) (by linarith)
  obtain ⟨q, hq⟩ := Metric.denseRange_iff.mp (Rat.denseRange_cast (𝕜 := ℝ)) (u + (m : ℝ))
    (min (ε / 2) (ε / (2 * 3))) hr
  refine ⟨q, ?_⟩
  let δ : ℝ := (q : ℝ) - (m : ℝ) - u
  have hq_abs : |δ| < min (ε / 2) (ε / (2 * 3)) := by
    have heq_abs : |u + (m : ℝ) - (q : ℝ)| = |δ| := by
      dsimp only [δ]; rw [← abs_neg]; congr 1; ring
    rwa [Real.dist_eq, heq_abs] at hq
  have hm0 : ((m : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]; exact ⟨m, by simp⟩
  have hd1 : dist ((u : ℝ) : UnitAddCircle) ((q : ℝ) : UnitAddCircle) < ε := by
    have hsub : ((u : ℝ) : UnitAddCircle) - ((q : ℝ) : UnitAddCircle) =
        -((δ : ℝ) : UnitAddCircle) := by
      dsimp only [δ]
      rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub, hm0, sub_zero, neg_sub]
    rw [dist_eq_norm, hsub, norm_neg]
    have hnorm : ‖((δ : ℝ) : UnitAddCircle)‖ ≤ |δ| := by
      rw [← Real.norm_eq_abs]
      exact QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (1 : ℝ)) (m := δ)
    exact hnorm.trans_lt ((hq_abs.trans_le (min_le_left _ _)).trans (half_lt_self hε))
  have hsqrt_lt : √2 < 3 := by
    have : √2 < √9 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    simpa [show (9 : ℝ) = 3 ^ 2 by norm_num] using this
  have hd2 : dist ((v : ℝ) : UnitAddCircle) ((((q : ℝ) * √2 : ℝ) : UnitAddCircle)) < ε := by
    have hdecomp : (((q : ℝ) * √2 : ℝ) : UnitAddCircle) -
        (m • ((√2 : ℝ) : UnitAddCircle) + ((u * √2 : ℝ) : UnitAddCircle)) =
        (((δ * √2 : ℝ) : UnitAddCircle)) := by
      have hreal : (q : ℝ) * √2 - ((m : ℝ) * √2 + u * √2) = δ * √2 := by
        dsimp only [δ]; ring
      rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul, ← QuotientAddGroup.mk_add,
        ← QuotientAddGroup.mk_sub, hreal]
    have hv_sub : ((v : ℝ) : UnitAddCircle) -
        (m • ((√2 : ℝ) : UnitAddCircle) + ((u * √2 : ℝ) : UnitAddCircle)) =
        ((v - u * √2 : ℝ) : UnitAddCircle) - m • ((√2 : ℝ) : UnitAddCircle) := by
      rw [sub_add_eq_sub_sub, sub_right_comm, ← QuotientAddGroup.mk_sub]
    have htri := dist_triangle ((v : ℝ) : UnitAddCircle)
      (m • ((√2 : ℝ) : UnitAddCircle) + ((u * √2 : ℝ) : UnitAddCircle))
      ((((q : ℝ) * √2 : ℝ) : UnitAddCircle))
    have hp2 : dist ((v : ℝ) : UnitAddCircle)
        (m • ((√2 : ℝ) : UnitAddCircle) + ((u * √2 : ℝ) : UnitAddCircle)) < ε / 2 := by
      rw [dist_eq_norm, hv_sub, ← dist_eq_norm]; exact hm
    have hp1 : dist (m • ((√2 : ℝ) : UnitAddCircle) + ((u * √2 : ℝ) : UnitAddCircle))
        ((((q : ℝ) * √2 : ℝ) : UnitAddCircle)) < ε / 2 := by
      rw [dist_comm, dist_eq_norm, hdecomp]
      have hnorm : ‖(((δ * √2 : ℝ) : UnitAddCircle))‖ ≤ |δ| * √2 := by
        calc ‖(((δ * √2 : ℝ) : UnitAddCircle))‖
            ≤ ‖δ * √2‖ :=
                QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (1 : ℝ))
                  (m := δ * √2)
          _ = |δ| * |√2| := by rw [Real.norm_eq_abs, abs_mul]
          _ = |δ| * √2 := by rw [abs_of_nonneg (Real.sqrt_nonneg 2)]
      have hq2 : |δ| < ε / (2 * 3) := hq_abs.trans_le (min_le_right _ _)
      have hlt3 : |δ| * √2 < (ε / (2 * 3)) * 3 := by
        by_cases hz : |δ| = 0
        · rw [hz, zero_mul]; positivity
        · exact mul_lt_mul hq2 hsqrt_lt.le (Real.sqrt_pos.mpr zero_lt_two) (by positivity)
      exact hnorm.trans_lt (hlt3.trans_eq (by ring))
    linarith
  rw [Prod.dist_eq, max_lt_iff]
  exact ⟨hd1, hd2⟩

/-- On a compact Polish metric space `X`, there exist a SOT-closed locally equicontinuous subgroup
`G ≤ LatticeIsometry C₀(X, ℝ)` with nowhere-dense orbits, a countable SOT-dense subgroup `G' ≤ G`,
a dense sequence `t₀ : ℕ → X` with pairwise disjoint `ptOrbitClosure G (t₀ p)`, valid combinatorial
data `(C, lam, L, b, c)` (`1 < C ≤ 11 / 10`, `StrictAnti lam`, `Tendsto lam atTop (𝓝 1)`), and two
length-`3` tuples `t, s ∈ N` (`IsNTuple G' t₀ 0 2`) such that:
1. `IsAlmostEquiv G t s`;
2. `¬ ∃ γ : G', orbitClosure G ![t 0, t 1, γ.1.latticeHomeomorph (t₀ 2)] = orbitClosure G s`
   (the exact printed exclusion of the `(p, q, ε)`-exceptional and comparison lemmas);
3. yet for some `ε > 0`, `IsPQEExceptional G' t₀ L b c 0 t ε 0 2 s` holds (`s` violates the printed
   conclusion for every neighborhood choice); and
4. for every equivalent norm `tripleNorm hcomb hlam_nn`, there exists `β ∈ [4 / 5, 1]^3` for which
   `‖∑ k, β k • evalRenormed _ hN (s k)‖ ≠ ∑ k, β k * aVecComparison L lam b c 0 t k`. -/
theorem exists_counterexample_printed_pqe_and_comparison :
    ∃ (X : Type) (_ : MetricSpace X) (_ : LocallyCompactSpace X) (_ : PolishSpace X)
      (G : Subgroup (LatticeIsometry C₀(X, ℝ))) (G' : Subgroup G) (t₀ : ℕ → X)
      (C : ℝ) (lam : ℕ → ℝ) (L : ℝ) (b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ)
      (c : ℕ → ℕ → ℕ) (t s : Fin 3 → X) (hcomb : IsCombinatorialMap G G' t₀ C lam L b c),
      IsClosed (G : Set (LatticeIsometry C₀(X, ℝ))) ∧
      (∀ x : X, IsNowhereDense (Set.range fun g : G ↦ g.1.latticeHomeomorph x)) ∧
      IsLocallyEquicontinuous
        (fun g : G ↦ ((g : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph : X → X)) ∧
      Countable G' ∧ Dense (G' : Set G) ∧
      DenseRange t₀ ∧
      (Pairwise fun p q ↦ Disjoint (ptOrbitClosure G (t₀ p)) (ptOrbitClosure G (t₀ q))) ∧
      1 < C ∧ C ≤ 11 / 10 ∧ StrictAnti lam ∧ Tendsto lam atTop (𝓝 1) ∧
      (∀ j, 1 < lam j ∧ lam j ≤ 11 / 10) ∧
      IsNTuple G' t₀ 0 2 t ∧ IsNTuple G' t₀ 0 2 s ∧
      IsAlmostEquiv G t s ∧
      (¬ ∃ γ : G',
        orbitClosure G ![t 0, t 1, (γ : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph (t₀ 2)] =
          orbitClosure G s) ∧
      (∃ ε > 0, IsPQEExceptional G' t₀ L b c 0 t ε 0 2 s) ∧
      (∀ (hlam_nn : ∀ j, 0 ≤ lam j) (hN : IsLatticeEquivNorm (tripleNorm hcomb hlam_nn)),
        ∃ β : Fin 3 → ℝ, (∀ k, 4 / 5 ≤ β k ∧ β k ≤ 1) ∧
          ‖∑ k : Fin 3, β k • evalRenormed (tripleNorm hcomb hlam_nn) hN (s k)‖ ≠
            ∑ k : Fin 3, β k * aVecComparison L lam b c 0 t k) := by
  let X := TorusSheetPoint
  let G := torusSheetGroup
  have hG_eq := isLocallyEquicontinuous_torusSheetGroup
  let G' : Subgroup G := ratTorusHom.range
  have hG'_count : Countable G' := by
    have : Countable (Multiplicative ℚ) := Multiplicative.toAdd.injective.countable
    exact Set.countable_coe_iff.mpr (Set.countable_range ratTorusHom)
  have hG'_dense : Dense (G' : Set G) := by
    rw [dense_iff_inter_open]
    rintro U hU ⟨⟨_, ab, rfl⟩, hab_U⟩
    let φ : UnitAddCircle × UnitAddCircle → G := fun p ↦
      ⟨torusSheetHom (Multiplicative.ofAdd p), ⟨Multiplicative.ofAdd p, rfl⟩⟩
    have hφ_cont : Continuous φ :=
      (torusSheetHom.continuous.comp continuous_ofAdd).subtype_mk _
    have hV_open : IsOpen (φ ⁻¹' U) := hU.preimage hφ_cont
    have hab_V : ab.toAdd ∈ φ ⁻¹' U := by
      simpa [φ] using hab_U
    obtain ⟨_, ⟨hq_V, q, rfl⟩⟩ := denseRange_ratPair.inter_open_nonempty _ hV_open
      ⟨ab.toAdd, hab_V⟩
    exact ⟨φ (((q : ℝ) : UnitAddCircle), (((q : ℝ) * √2 : ℝ) : UnitAddCircle)),
      hq_V, ⟨Multiplicative.ofAdd q, rfl⟩⟩
  let s₀ : SheetThree := ⟨0, by simp⟩
  let s₁ : SheetThree := ⟨1, by simp⟩
  let s₂ : SheetThree := ⟨2, by simp⟩
  have : Nonempty X := ⟨(s₀, 0, 0)⟩
  obtain ⟨u₀, hu₀_dense, hu₀_disj⟩ :=
    exists_dense_seq_disjoint_orbitClosure G hG_eq isNowhereDense_torusSheetGroup
  obtain ⟨_, ⟨hm₀_in, ⟨m₀, rfl⟩⟩⟩ := hu₀_dense.inter_open_nonempty {q : X | q.1 = s₀}
    ((isOpen_sheetThree_singleton s₀).preimage continuous_fst) ⟨(s₀, 0, 0), rfl⟩
  obtain ⟨_, ⟨hm₁_in, ⟨m₁, rfl⟩⟩⟩ := hu₀_dense.inter_open_nonempty {q : X | q.1 = s₁}
    ((isOpen_sheetThree_singleton s₁).preimage continuous_fst) ⟨(s₁, 0, 0), rfl⟩
  obtain ⟨_, ⟨hm₂_in, ⟨m₂, rfl⟩⟩⟩ := hu₀_dense.inter_open_nonempty {q : X | q.1 = s₂}
    ((isOpen_sheetThree_singleton s₂).preimage continuous_fst) ⟨(s₂, 0, 0), rfl⟩
  have hm₀₁ : m₀ ≠ m₁ := fun h ↦ by
    have h0 : (u₀ m₀).1 = s₀ := hm₀_in; have h1 : (u₀ m₁).1 = s₁ := hm₁_in
    rw [h, h1] at h0; have hv := congrArg Subtype.val h0; norm_num [s₀, s₁] at hv
  have hm₀₂ : m₀ ≠ m₂ := fun h ↦ by
    have h0 : (u₀ m₀).1 = s₀ := hm₀_in; have h2 : (u₀ m₂).1 = s₂ := hm₂_in
    rw [h, h2] at h0; have hv := congrArg Subtype.val h0; norm_num [s₀, s₂] at hv
  have hm₁₂ : m₁ ≠ m₂ := fun h ↦ by
    have h1 : (u₀ m₁).1 = s₁ := hm₁_in; have h2 : (u₀ m₂).1 = s₂ := hm₂_in
    rw [h, h2] at h1; have hv := congrArg Subtype.val h1; norm_num [s₁, s₂] at hv
  let σ := permThree hm₀₁ hm₀₂ hm₁₂
  let t₀ : ℕ → X := u₀ ∘ σ
  have ht₀_dense : DenseRange t₀ := denseRange_iff_closure_range.mpr <| by
    rw [Set.range_comp, σ.surjective.range_eq, Set.image_univ]
    exact hu₀_dense.closure_range
  have ht₀_disj : Pairwise fun p q ↦ Disjoint (ptOrbitClosure G (t₀ p)) (ptOrbitClosure G (t₀ q)) :=
    fun p q hpq ↦ hu₀_disj (σ.injective.ne hpq)
  have ht0_fst : (t₀ 0).1 = s₀ := by
    change (u₀ (permThree hm₀₁ hm₀₂ hm₁₂ 0)).1 = s₀
    rw [permThree_zero]; exact hm₀_in
  have ht1_fst : (t₀ 1).1 = s₁ := by
    change (u₀ (permThree hm₀₁ hm₀₂ hm₁₂ 1)).1 = s₁
    rw [permThree_one]; exact hm₁_in
  have ht2_fst : (t₀ 2).1 = s₂ := by
    change (u₀ (permThree hm₀₁ hm₀₂ hm₁₂ 2)).1 = s₂
    rw [permThree_two]; exact hm₂_in
  let C : ℝ := 11 / 10
  let L := bScaleL C stdLam
  let b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ := bMap G G' t₀ L hG'_count
  have hcomb : IsCombinatorialMap G G' t₀ C stdLam L b cMap :=
    isCombinatorialMap_bMap G G' hG'_count t₀ stdLam_strictAnti.antitone stdLam_zero_lt
  let gHalf : G :=
    ⟨torusSheetHom (Multiplicative.ofAdd ((((1 / 2 : ℚ) : ℝ) : UnitAddCircle), 0)),
      ⟨Multiplicative.ofAdd ((((1 / 2 : ℚ) : ℝ) : UnitAddCircle), 0), rfl⟩⟩
  let gHalf' : G' := ⟨ratTorusHom (Multiplicative.ofAdd (1 / 2 : ℚ)),
    ⟨Multiplicative.ofAdd (1 / 2 : ℚ), rfl⟩⟩
  let t : Fin 3 → X := ![t₀ 0, t₀ 1, t₀ 2]
  let s : Fin 3 → X := ![gHalf'.1.1.latticeHomeomorph (t₀ 0), t₀ 1, t₀ 2]
  have ht_nt : IsNTuple G' t₀ 0 2 t := ⟨by omega, fun k ↦ by
    fin_cases k <;> simpa [t] using self_mem_gPrimeOrbit G' _⟩
  have hs_nt : IsNTuple G' t₀ 0 2 s := ⟨by omega, fun k ↦ by
    fin_cases k
    · exact ⟨gHalf', rfl⟩
    · simpa [s] using self_mem_gPrimeOrbit G' (t₀ 1)
    · simpa [s] using self_mem_gPrimeOrbit G' (t₀ 2)⟩
  have hs0_eq : gHalf'.1.1.latticeHomeomorph (t₀ 0) = gHalf.1.latticeHomeomorph (t₀ 0) := by
    rcases h0 : t₀ 0 with ⟨j₀, z₀, y₀⟩
    have hj₀ : j₀ = s₀ := by rw [← ht0_fst, h0]
    subst hj₀
    simp only [gHalf', gHalf, ratTorusHom, MonoidHom.coe_mk, OneHom.coe_mk,
      torusSheetHom_apply, toAdd_ofAdd,
      LatticeIsometry.latticeHomeomorph_compHomeomorphLatticeIsometry, torusSheetHomeo_apply,
      s₀, ↓reduceIte]
  have halm : IsAlmostEquiv G t s := by
    rw [isAlmostEquiv_iff G (by omega : 1 ≤ 2)]
    constructor
    · have h01 : tupleAct gHalf.1 (tupleSlice t 0 1 (Nat.zero_le _) (by omega)) =
          tupleSlice s 0 1 (Nat.zero_le _) (by omega) := funext fun k ↦ by
        fin_cases k
        · simpa [tupleAct_apply, tupleSlice_apply, t, s] using hs0_eq.symm
        · rcases h1 : t₀ 1 with ⟨j₁, z₁, y₁⟩
          have hj₁ : j₁ = s₁ := by rw [← ht1_fst, h1]
          subst hj₁
          change (gHalf.1.latticeHomeomorph (t 1)) = s 1
          simp only [t, s, Matrix.cons_val_one, Matrix.cons_val_zero, h1, gHalf,
            torusSheetHom_apply, toAdd_ofAdd,
            LatticeIsometry.latticeHomeomorph_compHomeomorphLatticeIsometry,
            torusSheetHomeo_apply, s₁, show ((1 : ℝ) = 0 ↔ False) by norm_num, ↓reduceIte,
            add_zero]
      exact ((mem_orbitClosure_iff_orbitClosure_eq hG_eq).mp (subset_closure ⟨gHalf, h01⟩)).symm
    · have h12 : tupleSlice t 1 2 (by omega) le_rfl = tupleSlice s 1 2 (by omega) le_rfl :=
        funext fun k ↦ by fin_cases k <;> rfl
      rw [h12]
  have hno_printed : ¬ ∃ γ : G',
      orbitClosure G ![t 0, t 1, (γ : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph (t₀ 2)] =
        orbitClosure G s := by
    rintro ⟨⟨_, q, rfl⟩, heq⟩
    have hmem : s ∈ orbitClosure G
        ![t 0, t 1, (ratTorusHom q).1.latticeHomeomorph (t₀ 2)] := by
      rw [heq]; exact self_mem_orbitClosure G s
    rw [orbitClosure_torusSheetGroup_eq] at hmem
    rcases hmem with ⟨⟨_, ab, rfl⟩, hact⟩
    let α := ab.toAdd.1; let β := ab.toAdd.2
    have h0 := congrFun hact 0; have h1 := congrFun hact 1; have h2 := congrFun hact 2
    rcases h0_eq : t₀ 0 with ⟨j₀, z₀, y₀⟩
    have hj₀ : j₀ = s₀ := by rw [← ht0_fst, h0_eq]
    subst hj₀
    rcases h1_eq : t₀ 1 with ⟨j₁, z₁, y₁⟩
    have hj₁ : j₁ = s₁ := by rw [← ht1_fst, h1_eq]
    subst hj₁
    rcases h2_eq : t₀ 2 with ⟨j₂, z₂, y₂⟩
    have hj₂ : j₂ = s₂ := by rw [← ht2_fst, h2_eq]
    subst hj₂
    change (torusSheetHom ab).latticeHomeomorph (t₀ 0) = gHalf'.1.1.latticeHomeomorph (t₀ 0) at h0
    rw [hs0_eq] at h0
    change (torusSheetHom ab).latticeHomeomorph (t₀ 1) = t₀ 1 at h1
    change (torusSheetHom ab).latticeHomeomorph ((ratTorusHom q).1.latticeHomeomorph (t₀ 2)) =
      t₀ 2 at h2
    simp only [h0_eq, h1_eq, h2_eq, gHalf, ratTorusHom,
      MonoidHom.coe_mk, OneHom.coe_mk, torusSheetHom_apply,
      toAdd_ofAdd, LatticeIsometry.latticeHomeomorph_compHomeomorphLatticeIsometry,
      torusSheetHomeo_apply, s₀, s₁, s₂,
      show ((1 : ℝ) = 0 ↔ False) by norm_num, show ((2 : ℝ) = 0 ↔ False) by norm_num,
      show ((2 : ℝ) = 1 ↔ False) by norm_num, ↓reduceIte, Prod.mk.injEq] at h0 h1 h2
    have hα : α = ((1 / 2 : ℚ) : ℝ) := add_left_cancel h0.2.1
    have hβ : β = 0 := add_eq_left.mp h1.2.1
    have h2z := h2.2.1
    have hq_sum : ((((q.toAdd : ℝ) : UnitAddCircle) +
        (((q.toAdd : ℝ) * √2 : ℝ) : UnitAddCircle)) + (α + β)) = 0 := by
      have : z₂ + ((((q.toAdd : ℝ) : UnitAddCircle) +
          (((q.toAdd : ℝ) * √2 : ℝ) : UnitAddCircle)) + (α + β)) = z₂ + 0 := by
        simpa [add_assoc] using h2z.trans (add_zero z₂).symm
      exact add_left_cancel this
    rw [hα, hβ, add_zero, ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add,
      AddCircle.coe_eq_zero_iff] at hq_sum
    rcases hq_sum with ⟨k, hk⟩
    have hk_eq : (q.toAdd : ℝ) + (q.toAdd : ℝ) * √2 + (1 / 2 : ℝ) = (k : ℝ) := by
      simpa [zsmul_eq_mul, one_div] using hk.symm
    by_cases hq0 : q.toAdd = 0
    · have hk2 : (2 * k : ℝ) = 1 := by
        have : (1 / 2 : ℝ) = k := by simpa [hq0] using hk_eq
        linarith
      have : 2 * k = 1 := by exact_mod_cast hk2
      omega
    · have hrat : √2 = (((k : ℚ) - 1 / 2 - q.toAdd) / q.toAdd : ℚ) := by
        have hqr : (q.toAdd : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq0
        push_cast; rw [eq_div_iff hqr]; linarith
      exact irrational_sqrt_two ⟨((k : ℚ) - 1 / 2 - q.toAdd) / q.toAdd, hrat.symm⟩
  let qTriple : ℚ → Fin 3 → X := fun q ↦
    ![t₀ 0, t₀ 1, (ratTorusHom (Multiplicative.ofAdd q)).1.latticeHomeomorph (t₀ 2)]
  have hqTriple_nt : ∀ q : ℚ, IsNTuple G' t₀ 0 2 (qTriple q) := fun q ↦ ⟨by omega, fun k ↦ by
    fin_cases k
    · simpa [qTriple] using self_mem_gPrimeOrbit G' (t₀ 0)
    · simpa [qTriple] using self_mem_gPrimeOrbit G' (t₀ 1)
    · exact ⟨⟨ratTorusHom (Multiplicative.ofAdd q), ⟨Multiplicative.ofAdd q, rfl⟩⟩, by
        simp [qTriple]⟩⟩
  have hqTriple_inj : Function.Injective (fun q : ℚ ↦ orbitClosure G (qTriple q)) :=
    fun q₁ q₂ heq ↦ by
      dsimp only at heq
      have hmem : qTriple q₂ ∈ orbitClosure G (qTriple q₁) := by
        rw [heq]; exact self_mem_orbitClosure G (qTriple q₂)
      rw [orbitClosure_torusSheetGroup_eq] at hmem
      rcases hmem with ⟨⟨_, ab, rfl⟩, hact⟩
      have h0 := congrFun hact 0; have h1 := congrFun hact 1; have h2 := congrFun hact 2
      rcases h0_eq : t₀ 0 with ⟨j₀, z₀, y₀⟩
      have hj₀ : j₀ = s₀ := by rw [← ht0_fst, h0_eq]
      subst hj₀
      rcases h1_eq : t₀ 1 with ⟨j₁, z₁, y₁⟩
      have hj₁ : j₁ = s₁ := by rw [← ht1_fst, h1_eq]
      subst hj₁
      rcases h2_eq : t₀ 2 with ⟨j₂, z₂, y₂⟩
      have hj₂ : j₂ = s₂ := by rw [← ht2_fst, h2_eq]
      subst hj₂
      change (torusSheetHom ab).latticeHomeomorph (t₀ 0) = t₀ 0 at h0
      change (torusSheetHom ab).latticeHomeomorph (t₀ 1) = t₀ 1 at h1
      change (torusSheetHom ab).latticeHomeomorph
        ((ratTorusHom (Multiplicative.ofAdd q₁)).1.latticeHomeomorph (t₀ 2)) =
        (ratTorusHom (Multiplicative.ofAdd q₂)).1.latticeHomeomorph (t₀ 2) at h2
      simp only [h0_eq, h1_eq, h2_eq, ratTorusHom,
        MonoidHom.coe_mk, OneHom.coe_mk, torusSheetHom_apply,
        toAdd_ofAdd, LatticeIsometry.latticeHomeomorph_compHomeomorphLatticeIsometry,
        torusSheetHomeo_apply, s₀, s₁, s₂,
        show ((1 : ℝ) = 0 ↔ False) by norm_num, show ((2 : ℝ) = 0 ↔ False) by norm_num,
        show ((2 : ℝ) = 1 ↔ False) by norm_num, ↓reduceIte, Prod.mk.injEq] at h0 h1 h2
      have hα : ab.toAdd.1 = 0 := add_eq_left.mp h0.2.1
      have hβ : ab.toAdd.2 = 0 := add_eq_left.mp h1.2.1
      have h2z := h2.2.1
      rw [hα, hβ, add_zero, add_zero] at h2z
      have hdiff_coe : (((q₁ - q₂ : ℚ) : ℝ) + ((q₁ - q₂ : ℚ) : ℝ) * √2 : ℝ) ∈
          Set.range (fun k : ℤ ↦ (k : ℝ)) := by
        have hzz : (((q₁ : ℝ) : UnitAddCircle) + (((q₁ : ℝ) * √2 : ℝ) : UnitAddCircle)) -
            (((q₂ : ℝ) : UnitAddCircle) + (((q₂ : ℝ) * √2 : ℝ) : UnitAddCircle)) = 0 :=
          sub_eq_zero.mpr (add_left_cancel h2z)
        rw [← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_sub,
          AddCircle.coe_eq_zero_iff] at hzz
        rcases hzz with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have hk' : ((q₁ : ℝ) + (q₁ : ℝ) * √2) - ((q₂ : ℝ) + (q₂ : ℝ) * √2) = (k : ℝ) := by
          simpa [zsmul_one] using hk.symm
        push_cast; linarith
      rcases hdiff_coe with ⟨k, hk⟩
      by_contra hne
      have hq_ne : q₁ - q₂ ≠ 0 := sub_ne_zero.mpr hne
      have hrat : √2 = (((k : ℚ) - (q₁ - q₂)) / (q₁ - q₂) : ℚ) := by
        have hqr : (q₁ : ℝ) - (q₂ : ℝ) ≠ 0 := by
          simpa only [Rat.cast_sub] using (Rat.cast_ne_zero (α := ℝ).mpr hq_ne)
        dsimp only at hk; push_cast at hk ⊢; rw [eq_div_iff hqr]; linarith
      exact irrational_sqrt_two ⟨((k : ℚ) - (q₁ - q₂)) / (q₁ - q₂), hrat.symm⟩
  have hinf02 : (orbitClosure G '' {u : Fin 3 → X | IsNTuple G' t₀ 0 2 u}).Infinite :=
    Set.infinite_of_injective_forall_mem hqTriple_inj fun q ↦ ⟨qTriple q, hqTriple_nt q, rfl⟩
  have hb_s_lt : b 0 s < L ^ (cMap 0 2 : ℕ) :=
    hcomb.b_lt_pow_of_infinite (i := 0) (n := 2) (by omega) hinf02 hs_nt
  have hL_pow_pos : 0 < L ^ (cMap 0 2 : ℕ) := pow_pos hcomb.pos_L _
  have hb_s_pos : 0 < b 0 s := hcomb.b_pos hs_nt
  let ε : ℝ := (L ^ (cMap 0 2 : ℕ) - b 0 s) / (2 * b 0 s)
  have hε_pos : 0 < ε := div_pos (sub_pos.mpr hb_s_lt) (by positivity)
  have hpqe_s : IsPQEExceptional G' t₀ L b cMap 0 t ε 0 2 s := by
    rw [isPQEExceptional_iff G' t₀ L b cMap 0 t ε le_rfl (by omega) (by omega) le_rfl s]
    refine ⟨hs_nt, ?_⟩
    simp only [and_self, ↓reduceIte]
    have hmul : (1 + ε) * b 0 s = (b 0 s + L ^ (cMap 0 2 : ℕ)) / 2 := by
      dsimp [ε]; field_simp [hb_s_pos.ne']; ring
    have hlt : (1 + ε) * b 0 s < L ^ (cMap 0 2 : ℕ) := by linarith
    exact (lt_inv_mul_iff₀ (by linarith : 0 < 1 + ε)).mpr hlt
  refine ⟨X, inferInstance, inferInstance, inferInstance, G, G', t₀, C, stdLam, L, b, cMap,
    t, s, hcomb, isClosed_torusSheetGroup, isNowhereDense_torusSheetGroup, hG_eq, hG'_count,
    hG'_dense, ht₀_dense, ht₀_disj, by norm_num, le_rfl, stdLam_strictAnti, stdLam_tendsto,
    stdLam_bounds, ht_nt, hs_nt, halm, hno_printed, ⟨ε, hε_pos, hpqe_s⟩, fun hlam_nn hN ↦ ?_⟩
  have hzeta_eq : ∀ j k : Fin 3, (j, k) ≠ (0, 2) →
      zetaMatrixOfTuple b 0 s j k = zetaComparison L b cMap 0 t j k := fun j k hne ↦ by
    by_cases hjk : j < k
    · have hne' : (j, k) ≠ (0, Fin.last 2) := hne
      rw [zetaMatrixOfTuple_of_lt b 0 s hjk,
        zetaComparison_eq_b_inv_of_isNTuple hcomb ht_nt hs_nt halm hjk hne', Nat.zero_add]
    · rw [zetaMatrixOfTuple_of_not_lt b 0 s hjk, zetaComparison_def]
      simp [hne, zetaMatrixOfTuple_of_not_lt b 0 t hjk]
  have hzeta_ne : zetaMatrixOfTuple b 0 s 0 2 ≠ zetaComparison L b cMap 0 t 0 2 := by
    change zetaMatrixOfTuple b 0 s 0 (Fin.last 2) ≠
      zetaComparison L b cMap 0 t 0 (Fin.last 2)
    rw [zetaMatrixOfTuple_zero_last b (by omega : 1 ≤ 2) 0 s, zetaComparison_def]
    simp only [↓reduceIte, zpow_neg, zpow_natCast]
    exact inv_injective.ne hb_s_lt.ne
  have ha0_ne : aVec stdLam b 0 s 0 ≠ aVecComparison L stdLam b cMap 0 t 0 := by
    exact upperTriDiagSolution_diff_zero_of_diff_last (by omega : 2 ≤ 3)
      (fun m ↦ stdLam_ne (0 + m.1)) rfl hzeta_eq hzeta_ne
  let β₁ : Fin 3 → ℝ := ![1, 1, 1]
  let β₂ : Fin 3 → ℝ := ![4 / 5, 1, 1]
  have hβ₁ : ∀ k : Fin 3, 4 / 5 ≤ β₁ k ∧ β₁ k ≤ 1 := fun k ↦ by
    fin_cases k <;> norm_num [β₁]
  have hβ₂ : ∀ k : Fin 3, 4 / 5 ≤ β₂ k ∧ β₂ k ≤ 1 := fun k ↦ by
    fin_cases k <;> norm_num [β₂]
  have heq1 := norm_linearComb_evalRenormed_eq_dot_aVec_Icc (hN := hN) hcomb hlam_nn
    stdLam_strictAnti.antitone stdLam_tendsto stdLam_bounds hG'_dense hG_eq ht₀_disj hs_nt hβ₁
  have heq2 := norm_linearComb_evalRenormed_eq_dot_aVec_Icc (hN := hN) hcomb hlam_nn
    stdLam_strictAnti.antitone stdLam_tendsto stdLam_bounds hG'_dense hG_eq ht₀_disj hs_nt hβ₂
  by_contra hfor
  push Not at hfor
  have h1 := heq1.symm.trans (hfor β₁ hβ₁)
  have h2 := heq2.symm.trans (hfor β₂ hβ₂)
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at h1 h2
  simp only [β₁, β₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, one_mul]
    at h1 h2
  exact ha0_ne (by linarith)

end PQEAndComparisonCounterexample

end Papers.arxiv_2405_11148

end
