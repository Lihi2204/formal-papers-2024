module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aziz Kharoof, "The geometry of simplicial
   distributions on suspension scenarios", arXiv:2412.10963 (v1),
   https://arxiv.org/abs/2412.10963v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_10963/README.md. -/

public import Papers.arxiv_2412_10963.Contextuality
import Mathlib.Tactic.Linarith
import TauCeti.Geometry.Convex.ConvexSpace.Defs

/-!
# Pointed Convex Spaces, Finite Joins, and Distributions on Disjoint Unions

Formalizes Section 3.1 of `arXiv:2412.10963v1`:

1. **Pointed convex space $A_\bullet$ (`PointedConvex`)**: elements $\langle \lambda, a \rangle$
   with $\lambda \in [0, 1]$ and $a \in A \sqcup \{\bullet\}$ satisfying
   $\lambda = 0 \iff a = \bullet$, equipped with its real convex space structure and
   endofunctoriality $f_\bullet \colon A_\bullet \to B_\bullet$.
2. **Finite join (coproduct in $\mathbf{Conv}$) (`ConvexJoin`)**: for a finite family
   $\{A_i\}_{i \in \iota}$ of real convex spaces, the join
   $\bigstar_{i \in \iota} A_i$ with structure maps $\kappa_i \colon A_i \to \bigstar_j A_j$,
   the universal coproduct equivalence `ConvexJoin.desc`, functoriality `ConvexJoin.map`,
   and equivalence preservation `ConvexJoin.congr`.
3. **Vertices of the join**: extremal points of $\bigstar_{i \in \iota} A_i$ are precisely the
   images $\kappa_i(a)$ of vertices $a \in A_i$.
4. **Distributions on a disjoint union**: the natural convex equivalence
   $\eta \colon D\left(\bigsqcup_{i \in \iota} X_i\right) \xrightarrow{\sim}
   \bigstar_{i \in \iota} D(X_i)$, inverse to the coproduct map induced by the inclusions
   $D(X_i) \hookrightarrow D\left(\bigsqcup_j X_j\right)$, together with its explicit component
   formula and naturality.

## Main declarations

- `Papers.arxiv_2412_10963.PointedConvex`,
  `Papers.arxiv_2412_10963.PointedConvex.instConvexSpace`,
  `Papers.arxiv_2412_10963.PointedConvex.map`: the pointed convex space $A_\bullet$ and its
  functorial action.
- `Papers.arxiv_2412_10963.ConvexJoin`,
  `Papers.arxiv_2412_10963.ConvexJoin.instConvexSpace`,
  `Papers.arxiv_2412_10963.ConvexJoin.kappa`,
  `Papers.arxiv_2412_10963.ConvexJoin.desc`,
  `Papers.arxiv_2412_10963.ConvexJoin.map`,
  `Papers.arxiv_2412_10963.ConvexJoin.congr`: finite join (coproduct) of convex spaces.
- `Papers.arxiv_2412_10963.isVertex_convexJoin_kappa_iff`,
  `Papers.arxiv_2412_10963.isVertex_convexJoin_iff`: characterization of vertices of a finite
  join.
- `Papers.arxiv_2412_10963.sigmaStdSimplexEquiv`,
  `Papers.arxiv_2412_10963.sigmaStdSimplexEquiv_comp_weight`,
  `Papers.arxiv_2412_10963.sigmaStdSimplexEquiv_comp_get_weights`,
  `Papers.arxiv_2412_10963.sigmaStdSimplexEquiv_naturality`: canonical convex equivalence
  between distributions on a disjoint union and the join of distribution spaces.

## Source correspondence

- Section 3.1 of `main.tex` (`arXiv:2412.10963v1`).

## Formalization Notes

None.
-/

public section

universe u v w

namespace Papers.arxiv_2412_10963

open Convexity

/-! ### 1. Pointed Convex Space $A_\bullet$ -/

/-- The pointed convex space $A_\bullet = \{\langle \lambda, a \rangle \in [0, 1] \times
(A \sqcup \{\bullet\}) \mid \lambda = 0 \iff a = \bullet\}$, representing $\bullet$ as `none`
and elements of $A$ as `some a`. -/
@[ext]
structure PointedConvex (A : Type u) where
  /-- Scalar weight $\lambda \in [0, 1]$. -/
  weight : ℝ
  /-- Underlying point in $A \sqcup \{\bullet\}$, encoded via `Option A`. -/
  val : Option A
  /-- Nonnegativity $0 \le \lambda$. -/
  weight_nonneg : 0 ≤ weight
  /-- Upper bound $\lambda \le 1$. -/
  weight_le_one : weight ≤ 1
  /-- Zero-weight characterization $\lambda = 0 \iff a = \bullet$. -/
  weight_eq_zero_iff : weight = 0 ↔ val = none

namespace PointedConvex

section Basic

variable {A : Type u}

/-- The zero element $\langle 0, \bullet \rangle \in A_\bullet$. -/
def zero : PointedConvex A where
  weight := 0
  val := none
  weight_nonneg := le_rfl
  weight_le_one := zero_le_one
  weight_eq_zero_iff := by simp

@[simp, grind =]
theorem zero_weight : (zero : PointedConvex A).weight = 0 := by rfl

@[simp, grind =]
theorem zero_val : (zero : PointedConvex A).val = none := by rfl

/-- The unit-weight embedding $a \mapsto \langle 1, a \rangle \in A_\bullet$. -/
def ofOne (a : A) : PointedConvex A where
  weight := 1
  val := some a
  weight_nonneg := zero_le_one
  weight_le_one := le_rfl
  weight_eq_zero_iff := by simp

@[simp, grind =]
theorem ofOne_weight (a : A) : (ofOne a).weight = 1 := by rfl

@[simp, grind =]
theorem ofOne_val (a : A) : (ofOne a).val = some a := by rfl

theorem ofOne_injective : Function.Injective (ofOne (A := A)) :=
  fun _ _ h ↦ Option.some.inj (congrArg PointedConvex.val h)

/-- Construct $\langle t, f(\cdot) \rangle \in A_\bullet$ from $t \in [0, 1]$ and
$f \colon t \ne 0 \to A$, sending $t = 0$ to $\langle 0, \bullet \rangle$. -/
noncomputable def ofOption (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (f : t ≠ 0 → A) :
    PointedConvex A where
  weight := t
  val := @dite (Option A) (t = 0) (Classical.propDecidable _) (fun _ ↦ none) (fun h ↦ some (f h))
  weight_nonneg := ht0
  weight_le_one := ht1
  weight_eq_zero_iff := by
    by_cases h : t = 0
    · simp [h]
    · simp [h]

@[simp, grind =]
theorem ofOption_weight (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (f : t ≠ 0 → A) :
    (ofOption t ht0 ht1 f).weight = t := by rfl

@[simp, grind =]
theorem ofOption_val_of_eq_zero {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (f : t ≠ 0 → A)
    (ht : t = 0) : (ofOption t ht0 ht1 f).val = none := by
  simp [ofOption, ht]

@[simp, grind =]
theorem ofOption_val_of_ne_zero {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (f : t ≠ 0 → A)
    (ht : t ≠ 0) : (ofOption t ht0 ht1 f).val = some (f ht) := by
  simp [ofOption, ht]

@[simp]
theorem ofOption_zero (ht0 : 0 ≤ (0 : ℝ)) (ht1 : (0 : ℝ) ≤ 1) (f : (0 : ℝ) ≠ 0 → A) :
    ofOption 0 ht0 ht1 f = zero :=
  PointedConvex.ext rfl (ofOption_val_of_eq_zero ht0 ht1 f rfl)

@[simp]
theorem ofOption_one (ht0 : 0 ≤ (1 : ℝ)) (ht1 : (1 : ℝ) ≤ 1) (f : (1 : ℝ) ≠ 0 → A) :
    ofOption 1 ht0 ht1 f = ofOne (f one_ne_zero) :=
  PointedConvex.ext rfl (ofOption_val_of_ne_zero ht0 ht1 f one_ne_zero)

theorem val_eq_none_iff (x : PointedConvex A) : x.val = none ↔ x.weight = 0 :=
  x.weight_eq_zero_iff.symm

theorem weight_ne_zero_iff (x : PointedConvex A) : x.weight ≠ 0 ↔ x.val.isSome := by
  rw [ne_eq, x.weight_eq_zero_iff, Option.isSome_iff_ne_none]

theorem weight_pos_iff (x : PointedConvex A) : 0 < x.weight ↔ x.val.isSome := by
  rw [← x.weight_ne_zero_iff]
  exact ⟨ne_of_gt, fun h ↦ lt_of_le_of_ne x.weight_nonneg (Ne.symm h)⟩

theorem eq_zero_of_weight_eq_zero {x : PointedConvex A} (hx : x.weight = 0) : x = zero :=
  PointedConvex.ext hx (x.weight_eq_zero_iff.1 hx)

/-- Extract the underlying element of $A$ from an element $x \in A_\bullet$ of nonzero weight. -/
def get (x : PointedConvex A) (hx : x.weight ≠ 0) : A :=
  x.val.get (x.weight_ne_zero_iff.1 hx)

theorem get_def (x : PointedConvex A) (hx : x.weight ≠ 0) :
    x.get hx = x.val.get (x.weight_ne_zero_iff.1 hx) := by rfl

@[grind =]
theorem val_eq_some_get (x : PointedConvex A) (hx : x.weight ≠ 0) :
    x.val = some (x.get hx) := by
  rw [get_def, Option.some_get]

@[simp, grind =]
theorem get_ofOne (a : A) (h : (ofOne a).weight ≠ 0) : (ofOne a).get h = a := by rfl

@[simp, grind =]
theorem get_ofOption {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (f : t ≠ 0 → A)
    (ht : (ofOption t ht0 ht1 f).weight ≠ 0) :
    (ofOption t ht0 ht1 f).get ht = f (ofOption_weight t ht0 ht1 f ▸ ht) := by
  apply Option.some.inj
  rw [← val_eq_some_get _ ht, ofOption_val_of_ne_zero ht0 ht1 f (ofOption_weight t ht0 ht1 f ▸ ht)]

theorem eq_ofOne_of_weight_eq_one {x : PointedConvex A} (hx : x.weight = 1) :
    x = ofOne (x.get (hx.symm ▸ one_ne_zero)) :=
  PointedConvex.ext hx (val_eq_some_get x (hx.symm ▸ one_ne_zero))

end Basic

/-! #### Convex Space Structure on $A_\bullet$ -/

section ConvexStructure

variable {A : Type u}

/-- Weighted sub-probability measure on $A$ attached to $x \in A_\bullet$. -/
private noncomputable def weightedFinsupp (x : PointedConvex A) : A →₀ ℝ :=
  match x.val with
  | none => 0
  | some a => Finsupp.single a x.weight

private lemma weightedFinsupp_zero : weightedFinsupp (zero : PointedConvex A) = 0 := by rfl

private lemma weightedFinsupp_ofOne (a : A) :
    weightedFinsupp (ofOne a) = Finsupp.single a (1 : ℝ) := by rfl

private lemma weightedFinsupp_nonneg (x : PointedConvex A) : 0 ≤ weightedFinsupp x := by
  cases h : x.val with
  | none => simp [weightedFinsupp, h]
  | some a => simp [weightedFinsupp, h, x.weight_nonneg]

private lemma sum_weightedFinsupp (x : PointedConvex A) :
    (weightedFinsupp x).sum (fun _ r ↦ r) = x.weight := by
  cases h : x.val with
  | none => simp [weightedFinsupp, h, x.weight_eq_zero_iff.2 h]
  | some a => simp [weightedFinsupp, h]

private lemma weightedFinsupp_eq_zero_of_weight_eq_zero {x : PointedConvex A}
    (hx : x.weight = 0) : weightedFinsupp x = 0 := by
  rw [eq_zero_of_weight_eq_zero hx, weightedFinsupp_zero]

/-- Aggregated sub-probability measure $M(w) = \sum_x w(x) \cdot \mu(x)$ on $A$. -/
private noncomputable def combFinsupp (w : StdSimplex ℝ (PointedConvex A)) : A →₀ ℝ :=
  w.weights.sum (fun x r ↦ r • weightedFinsupp x)

/-- Total weight $\zeta(w) = \sum_x w(x) \cdot x.\mathrm{weight}$. -/
private noncomputable def combWeight (w : StdSimplex ℝ (PointedConvex A)) : ℝ :=
  w.weights.sum (fun x r ↦ r * x.weight)

private lemma combFinsupp_nonneg (w : StdSimplex ℝ (PointedConvex A)) : 0 ≤ combFinsupp w :=
  Finsupp.sum_nonneg fun x _ ↦ smul_nonneg (w.weights_nonneg x) (weightedFinsupp_nonneg x)

private lemma sum_combFinsupp (w : StdSimplex ℝ (PointedConvex A)) :
    (combFinsupp w).sum (fun _ r ↦ r) = combWeight w := by
  rw [combFinsupp, combWeight, Finsupp.sum_sum_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  refine Finsupp.sum_congr fun x _ ↦ ?_
  rw [Finsupp.sum_smul_index' (fun _ ↦ rfl)]
  simp only [Finsupp.sum, smul_eq_mul, ← Finset.mul_sum]
  exact congrArg (w.weights x * ·) (sum_weightedFinsupp x)

private lemma combWeight_nonneg (w : StdSimplex ℝ (PointedConvex A)) : 0 ≤ combWeight w :=
  Finsupp.sum_nonneg fun x _ ↦ mul_nonneg (w.weights_nonneg x) x.weight_nonneg

private lemma combWeight_le_one (w : StdSimplex ℝ (PointedConvex A)) : combWeight w ≤ 1 := by
  rw [combWeight, ← w.total]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  simpa using mul_le_mul_of_nonneg_left x.weight_le_one (w.weights_nonneg x)

private lemma combFinsupp_eq_zero_of_combWeight_eq_zero
    {w : StdSimplex ℝ (PointedConvex A)} (hw : combWeight w = 0) : combFinsupp w = 0 := by
  have hsum : ∑ a ∈ (combFinsupp w).support, combFinsupp w a = 0 :=
    (sum_combFinsupp w).trans hw
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ combFinsupp_nonneg w a).1 hsum
  ext a
  by_cases ha : a ∈ (combFinsupp w).support
  · exact hzero a ha
  · exact Finsupp.notMem_support_iff.1 ha

private lemma combWeight_map {κ : Type*} (w : StdSimplex ℝ κ) (f : κ → PointedConvex A) :
    combWeight (w.map f) = w.weights.sum (fun i r ↦ r * (f i).weight) := by
  rw [combWeight, StdSimplex.weights_map,
    Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]

private lemma combFinsupp_map {κ : Type*} (w : StdSimplex ℝ κ) (f : κ → PointedConvex A) :
    combFinsupp (w.map f) = w.weights.sum (fun i r ↦ r • weightedFinsupp (f i)) := by
  rw [combFinsupp, StdSimplex.weights_map,
    Finsupp.sum_mapDomain_index (fun x ↦ zero_smul ℝ (weightedFinsupp x))
      (fun x r₁ r₂ ↦ add_smul r₁ r₂ (weightedFinsupp x))]

/-- Normalized distribution $\frac{1}{\zeta(w)} M(w) \in D(A)$ when $\zeta(w) \ne 0$. -/
private noncomputable def normalizedSimplex (w : StdSimplex ℝ (PointedConvex A))
    (hw : combWeight w ≠ 0) : StdSimplex ℝ A where
  weights := (combWeight w)⁻¹ • combFinsupp w
  nonneg := smul_nonneg (inv_nonneg.2 (combWeight_nonneg w)) (combFinsupp_nonneg w)
  total := by
    rw [Finsupp.sum_smul_index' (fun _ ↦ rfl)]
    have hmul : ((combFinsupp w).sum fun _ r ↦ (combWeight w)⁻¹ • r) =
        (combWeight w)⁻¹ * (combFinsupp w).sum (fun _ r ↦ r) := by
      simp only [Finsupp.sum, smul_eq_mul, Finset.mul_sum]
    rw [hmul, sum_combFinsupp, inv_mul_cancel₀ hw]

private lemma weights_normalizedSimplex (w : StdSimplex ℝ (PointedConvex A))
    (hw : combWeight w ≠ 0) :
    (normalizedSimplex w hw).weights = (combWeight w)⁻¹ • combFinsupp w := by rfl

/-- Convex combination operation on $A_\bullet$: computes $\langle \zeta(w),
\mathrm{sConvexComb}(\zeta(w)^{-1} M(w)) \rangle$ when $\zeta(w) \ne 0$, and
$\langle 0, \bullet \rangle$ otherwise. -/
noncomputable def sConvexComb [ConvexSpace ℝ A]
    (w : StdSimplex ℝ (PointedConvex A)) : PointedConvex A :=
  ofOption (combWeight w) (combWeight_nonneg w) (combWeight_le_one w)
    (fun hw ↦ ConvexSpace.sConvexComb (normalizedSimplex w hw))

private lemma sConvexComb_weight [ConvexSpace ℝ A] (w : StdSimplex ℝ (PointedConvex A)) :
    (PointedConvex.sConvexComb w).weight = combWeight w := by rfl

private lemma weightedFinsupp_sConvexComb [ConvexSpace ℝ A] (w : StdSimplex ℝ (PointedConvex A)) :
    weightedFinsupp (PointedConvex.sConvexComb w) =
      if hw : combWeight w = 0 then 0
      else Finsupp.single (ConvexSpace.sConvexComb (normalizedSimplex w hw)) (combWeight w) := by
  split_ifs with hw
  · exact weightedFinsupp_eq_zero_of_weight_eq_zero hw
  · simp only [weightedFinsupp, PointedConvex.sConvexComb,
      ofOption_val_of_ne_zero _ _ _ hw, ofOption_weight]

private lemma combWeight_join (f : StdSimplex ℝ (StdSimplex ℝ (PointedConvex A))) :
    combWeight f.join = f.weights.sum (fun w r ↦ r * combWeight w) := by
  rw [combWeight, StdSimplex.weights_join,
    Finsupp.sum_sum_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
  refine Finsupp.sum_congr fun w _ ↦ ?_
  rw [Finsupp.sum_smul_index' (fun _ ↦ zero_mul _)]
  simp only [combWeight, Finsupp.sum, smul_eq_mul, Finset.mul_sum, mul_assoc]

private lemma combFinsupp_join (f : StdSimplex ℝ (StdSimplex ℝ (PointedConvex A))) :
    combFinsupp f.join = f.weights.sum (fun w r ↦ r • combFinsupp w) := by
  rw [combFinsupp, StdSimplex.weights_join,
    Finsupp.sum_sum_index (fun x ↦ zero_smul ℝ (weightedFinsupp x))
      (fun x r₁ r₂ ↦ add_smul r₁ r₂ (weightedFinsupp x))]
  refine Finsupp.sum_congr fun w _ ↦ ?_
  rw [Finsupp.sum_smul_index' (fun x ↦ zero_smul ℝ (weightedFinsupp x))]
  simp only [combFinsupp, Finsupp.sum, Finset.smul_sum, smul_eq_mul, mul_smul]

/-- Real convex space structure on the pointed convex space $A_\bullet$. -/
noncomputable instance instConvexSpace [ConvexSpace ℝ A] :
    ConvexSpace ℝ (PointedConvex A) where
  sConvexComb := PointedConvex.sConvexComb
  sConvexComb_single x := by
    have hcw : combWeight (StdSimplex.single x) = x.weight := by simp [combWeight]
    by_cases hx : x.weight = 0
    · exact (eq_zero_of_weight_eq_zero (x := PointedConvex.sConvexComb (StdSimplex.single x))
        (by rw [sConvexComb_weight, hcw, hx])).trans (eq_zero_of_weight_eq_zero hx).symm
    · have hcw_ne : combWeight (StdSimplex.single x) ≠ 0 := by rwa [hcw]
      have hnorm : normalizedSimplex (StdSimplex.single x) hcw_ne =
          StdSimplex.single (x.get hx) := by
        ext : 1
        rw [weights_normalizedSimplex, combFinsupp, StdSimplex.weights_single,
          Finsupp.sum_single_index (zero_smul ℝ (weightedFinsupp x)), one_smul, hcw]
        simp [weightedFinsupp, val_eq_some_get x hx, Finsupp.smul_single, smul_eq_mul,
          inv_mul_cancel₀ hx]
      exact PointedConvex.ext hcw (by
        change (ofOption (combWeight _) _ _ _).val = x.val
        rw [ofOption_val_of_ne_zero _ _ _ hcw_ne, hnorm, ConvexSpace.sConvexComb_single,
          val_eq_some_get x hx])
  assoc f := by
    classical
    have hcw_eq : combWeight (f.map PointedConvex.sConvexComb) = combWeight f.join := by
      rw [combWeight_map, combWeight_join]; rfl
    by_cases hZ : combWeight f.join = 0
    · exact (eq_zero_of_weight_eq_zero (hcw_eq.trans hZ)).trans
        (eq_zero_of_weight_eq_zero (x := PointedConvex.sConvexComb f.join) hZ).symm
    · have hZ' : combWeight (f.map PointedConvex.sConvexComb) ≠ 0 := hcw_eq.symm ▸ hZ
      let Z : ℝ := combWeight f.join
      let G0 : StdSimplex ℝ A →₀ ℝ := f.weights.sum fun w r ↦
        if hw : combWeight w = 0 then 0
        else Finsupp.single (normalizedSimplex w hw) (r * combWeight w)
      let G : StdSimplex ℝ (StdSimplex ℝ A) :=
        { weights := Z⁻¹ • G0
          nonneg := smul_nonneg (inv_nonneg.2 (combWeight_nonneg f.join))
            (Finsupp.sum_nonneg fun w _ ↦ by
              split_ifs with hw
              · exact le_rfl
              · exact Finsupp.single_nonneg.2
                  (mul_nonneg (f.weights_nonneg w) (combWeight_nonneg w)))
          total := by
            rw [Finsupp.sum_smul_index' (fun _ ↦ rfl)]
            have hmul : (G0.sum fun _ s ↦ Z⁻¹ • s) = Z⁻¹ * G0.sum (fun _ s ↦ s) := by
              simp only [Finsupp.sum, smul_eq_mul, Finset.mul_sum]
            rw [hmul, Finsupp.sum_sum_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
            have hG0 : (f.weights.sum fun w r ↦
                (if hw : combWeight w = 0 then (0 : StdSimplex ℝ A →₀ ℝ)
                else Finsupp.single (normalizedSimplex w hw) (r * combWeight w)).sum
                  (fun _ s ↦ s)) = Z := by
              change _ = combWeight f.join
              rw [combWeight_join]
              refine Finsupp.sum_congr fun w _ ↦ ?_
              split_ifs with hw <;> simp [hw]
            rw [hG0, inv_mul_cancel₀ hZ] }
      have hG_map : G.map ConvexSpace.sConvexComb =
          normalizedSimplex (f.map PointedConvex.sConvexComb) hZ' := by
        ext : 1
        simp only [StdSimplex.weights_map, weights_normalizedSimplex, hcw_eq, combFinsupp_map,
          G, Finsupp.mapDomain_smul]
        congr 1
        dsimp only [G0]
        rw [Finsupp.sum, Finsupp.sum, Finsupp.mapDomain_finsetSum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [weightedFinsupp_sConvexComb]
        split_ifs with hw <;> simp [Finsupp.smul_single, smul_eq_mul]
      have hG_join : G.join = normalizedSimplex f.join hZ := by
        ext : 1
        simp only [StdSimplex.weights_join, weights_normalizedSimplex, combFinsupp_join, G]
        rw [Finsupp.sum_smul_index' (fun d ↦ zero_smul ℝ d.weights)]
        have hpull : (G0.sum fun d s ↦ (Z⁻¹ • s) • d.weights) =
            Z⁻¹ • G0.sum (fun d s ↦ s • d.weights) := by
          simp only [Finsupp.sum, Finset.smul_sum, smul_eq_mul, mul_smul]
        rw [hpull]
        congr 1
        rw [Finsupp.sum_sum_index (fun d ↦ zero_smul ℝ d.weights)
          (fun d r₁ r₂ ↦ add_smul r₁ r₂ d.weights)]
        refine Finsupp.sum_congr fun w _ ↦ ?_
        split_ifs with hw
        · simp [combFinsupp_eq_zero_of_combWeight_eq_zero hw]
        · rw [Finsupp.sum_single_index (zero_smul ℝ (normalizedSimplex w hw).weights),
            weights_normalizedSimplex, smul_smul, mul_assoc, mul_inv_cancel₀ hw, mul_one]
      exact PointedConvex.ext hcw_eq (by
        change (ofOption (combWeight _) _ _ _).val = (ofOption (combWeight _) _ _ _).val
        rw [ofOption_val_of_ne_zero _ _ _ hZ', ofOption_val_of_ne_zero _ _ _ hZ,
          ← hG_map, ← hG_join, ConvexSpace.assoc G])

@[simp, grind =]
theorem weight_sConvexComb [ConvexSpace ℝ A] (w : StdSimplex ℝ (PointedConvex A)) :
    (ConvexSpace.sConvexComb w).weight = w.weights.sum (fun x r ↦ r * x.weight) := by rfl

@[simp, grind =]
theorem weight_iConvexComb {ι : Type*} [ConvexSpace ℝ A]
    (w : StdSimplex ℝ ι) (f : ι → PointedConvex A) :
    (iConvexComb w f).weight = w.weights.sum (fun i r ↦ r * (f i).weight) :=
  combWeight_map w f

@[simp, grind =]
theorem weight_convexCombPair [ConvexSpace ℝ A] (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t = 1) (x y : PointedConvex A) :
    (convexCombPair s t hs ht hst x y).weight = s * x.weight + t * y.weight := by
  rw [convexCombPair, weight_sConvexComb, StdSimplex.weights_duple,
    Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
    Finsupp.sum_single_index (zero_mul _), Finsupp.sum_single_index (zero_mul _)]

/-- The embedding $a \mapsto \langle 1, a \rangle \colon A \to A_\bullet$ is affine. -/
theorem isAffineMap_ofOne [ConvexSpace ℝ A] : IsAffineMap ℝ (ofOne (A := A)) where
  map_sConvexComb w := by
    have hcw : combWeight (w.map ofOne) = 1 := by
      rw [combWeight_map]; simp only [ofOne_weight, mul_one, w.total]
    have hcw_ne : combWeight (w.map ofOne) ≠ 0 := hcw.symm ▸ one_ne_zero
    have hnorm : normalizedSimplex (w.map ofOne) hcw_ne = w := by
      ext : 1
      rw [weights_normalizedSimplex, hcw, inv_one, one_smul, combFinsupp_map]
      simp only [weightedFinsupp_ofOne, Finsupp.smul_single, smul_eq_mul, mul_one,
        Finsupp.sum_single]
    exact PointedConvex.ext hcw.symm (by
      change some (ConvexSpace.sConvexComb w) = (ofOption (combWeight _) _ _ _).val
      rw [ofOption_val_of_ne_zero _ _ _ hcw_ne, hnorm])

@[simp]
theorem ofOne_sConvexComb [ConvexSpace ℝ A] (w : StdSimplex ℝ A) :
    ofOne (ConvexSpace.sConvexComb w) = ConvexSpace.sConvexComb (w.map ofOne) :=
  isAffineMap_ofOne.map_sConvexComb w

@[simp]
theorem ofOne_convexCombPair [ConvexSpace ℝ A] (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t = 1) (a b : A) :
    ofOne (convexCombPair s t hs ht hst a b) =
      convexCombPair s t hs ht hst (ofOne a) (ofOne b) :=
  isAffineMap_ofOne.map_convexCombPair hs ht hst a b

/-- A convex combination of elements of $A_\bullet$ vanishing on the support of $w$ is `zero`. -/
theorem iConvexComb_eq_zero_of_forall_zero {ι : Type*} [ConvexSpace ℝ A]
    (w : StdSimplex ℝ ι) (f : ι → PointedConvex A)
    (hf : ∀ i : ι, w.weights i ≠ 0 → f i = zero) :
    iConvexComb w f = zero := by
  apply eq_zero_of_weight_eq_zero
  rw [weight_iConvexComb, Finsupp.sum]
  exact Finset.sum_eq_zero fun i hi ↦ by
    rw [hf i (Finsupp.mem_support_iff.1 hi), zero_weight, mul_zero]

/-- A convex combination of elements of $A_\bullet$ supported at a single index $i_0$ where
$f(i_0) = \langle 1, a \rangle$ equals $\langle w(i_0), a \rangle$. -/
theorem iConvexComb_single_ofOne {ι : Type*} [ConvexSpace ℝ A]
    (w : StdSimplex ℝ ι) (f : ι → PointedConvex A) (i₀ : ι) (a : A)
    (h₀ : f i₀ = ofOne a) (hne : ∀ i : ι, i ≠ i₀ → w.weights i ≠ 0 → f i = zero) :
    iConvexComb w f =
      ofOption (w.weights i₀) (w.weights_nonneg i₀) (w.weights_apply_le_one i₀) (fun _ ↦ a) := by
  have hcw : combWeight (w.map f) = w.weights i₀ := by
    rw [combWeight_map, Finsupp.sum_eq_single i₀]
    · rw [h₀, ofOne_weight, mul_one]
    · intro i hi hne'
      rw [hne i hne' hi, zero_weight, mul_zero]
    · intro _; exact zero_mul _
  by_cases hw0 : w.weights i₀ = 0
  · exact (eq_zero_of_weight_eq_zero ((weight_iConvexComb w f).trans
      ((combWeight_map w f).symm.trans (hcw.trans hw0)))).trans
      (eq_zero_of_weight_eq_zero (by rw [ofOption_weight, hw0])).symm
  · have hcw_ne : combWeight (w.map f) ≠ 0 := by rwa [hcw]
    have hnorm : normalizedSimplex (w.map f) hcw_ne = StdSimplex.single a := by
      ext : 1
      rw [weights_normalizedSimplex, hcw, combFinsupp_map]
      have hsum : (w.weights.sum fun i r ↦ r • weightedFinsupp (f i)) =
          Finsupp.single a (w.weights i₀) := by
        rw [Finsupp.sum_eq_single i₀]
        · rw [h₀, weightedFinsupp_ofOne, Finsupp.smul_single, smul_eq_mul, mul_one]
        · intro i hi hne'
          rw [hne i hne' hi, weightedFinsupp_zero, smul_zero]
        · intro _; exact zero_smul ℝ _
      rw [hsum, Finsupp.smul_single, smul_eq_mul, inv_mul_cancel₀ hw0, StdSimplex.weights_single]
    exact PointedConvex.ext hcw (by
      change (ofOption (combWeight _) _ _ _).val = (ofOption (w.weights i₀) _ _ _).val
      rw [ofOption_val_of_ne_zero _ _ _ hcw_ne, hnorm, ConvexSpace.sConvexComb_single,
        ofOption_val_of_ne_zero _ _ _ hw0])

/-- Binary convex combination of $\langle 0, \bullet \rangle$ with any $x \in A_\bullet$. -/
theorem convexCombPair_zero_left [ConvexSpace ℝ A] (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t = 1) (x : PointedConvex A) :
    convexCombPair s t hs ht hst zero x =
      ofOption (t * x.weight) (mul_nonneg ht x.weight_nonneg)
        (by nlinarith [x.weight_nonneg, x.weight_le_one])
        (fun htx ↦ x.get (right_ne_zero_of_mul htx)) := by
  have hcw : combWeight (StdSimplex.duple zero x hs ht hst) = t * x.weight := by
    have hw := weight_convexCombPair s t hs ht hst zero x
    rw [zero_weight, mul_zero, zero_add] at hw
    exact hw
  by_cases htx : t * x.weight = 0
  · exact (eq_zero_of_weight_eq_zero (by rw [weight_convexCombPair, zero_weight, mul_zero, zero_add,
      htx])).trans (eq_zero_of_weight_eq_zero (by rw [ofOption_weight, htx])).symm
  · have hcw_ne : combWeight (StdSimplex.duple zero x hs ht hst) ≠ 0 := by rwa [hcw]
    have hx : x.weight ≠ 0 := right_ne_zero_of_mul htx
    have hnorm : normalizedSimplex (StdSimplex.duple zero x hs ht hst) hcw_ne =
        StdSimplex.single (x.get hx) := by
      ext : 1
      rw [weights_normalizedSimplex, hcw, combFinsupp, StdSimplex.weights_duple,
        Finsupp.sum_add_index' (fun y ↦ zero_smul ℝ (weightedFinsupp y))
          (fun y r₁ r₂ ↦ add_smul r₁ r₂ (weightedFinsupp y)),
        Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
        weightedFinsupp_zero, smul_zero, zero_add]
      simp only [weightedFinsupp, val_eq_some_get x hx, Finsupp.smul_single, smul_eq_mul,
        inv_mul_cancel₀ htx, StdSimplex.weights_single]
    exact PointedConvex.ext hcw (by
      change (ofOption (combWeight _) _ _ _).val = (ofOption (t * x.weight) _ _ _).val
      rw [ofOption_val_of_ne_zero _ _ _ hcw_ne, hnorm, ConvexSpace.sConvexComb_single,
        ofOption_val_of_ne_zero _ _ _ htx])

/-- Binary convex combination of $x \in A_\bullet$ with $\langle 0, \bullet \rangle$. -/
theorem convexCombPair_zero_right [ConvexSpace ℝ A] (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t = 1) (x : PointedConvex A) :
    convexCombPair s t hs ht hst x zero =
      ofOption (s * x.weight) (mul_nonneg hs x.weight_nonneg)
        (by nlinarith [x.weight_nonneg, x.weight_le_one])
        (fun hsx ↦ x.get (right_ne_zero_of_mul hsx)) := by
  rw [convexCombPair_symm]
  exact convexCombPair_zero_left t s ht hs ((add_comm t s).trans hst) x

/-! #### Functoriality $f_\bullet \colon A_\bullet \to B_\bullet$ -/

private lemma weightedFinsupp_map_aux {B : Type v} (f : A → B) (x : PointedConvex A) :
    weightedFinsupp
        ({ weight := x.weight
           val := x.val.map f
           weight_nonneg := x.weight_nonneg
           weight_le_one := x.weight_le_one
           weight_eq_zero_iff := by rw [x.weight_eq_zero_iff, Option.map_eq_none_iff] } :
          PointedConvex B) =
      (weightedFinsupp x).mapDomain f := by
  cases x with
  | mk wt v h0 h1 hz =>
    cases v <;> simp [weightedFinsupp]

/-- Functorial action $f_\bullet \colon A_\bullet \to B_\bullet$ of an affine map
$f \colon A \to B$, defined by $f_\bullet(\langle \lambda, a \rangle) = \langle \lambda, f(a)
\rangle$. -/
noncomputable def map {B : Type v} [ConvexSpace ℝ A] [ConvexSpace ℝ B]
    (f : ConvexSpace.AffineMap ℝ A B) :
    ConvexSpace.AffineMap ℝ (PointedConvex A) (PointedConvex B) where
  toFun x :=
    { weight := x.weight
      val := x.val.map f
      weight_nonneg := x.weight_nonneg
      weight_le_one := x.weight_le_one
      weight_eq_zero_iff := by rw [x.weight_eq_zero_iff, Option.map_eq_none_iff] }
  isAffineMap_toFun :=
    { map_sConvexComb := fun w ↦ by
        let g : PointedConvex A → PointedConvex B := fun x ↦
          { weight := x.weight
            val := x.val.map f
            weight_nonneg := x.weight_nonneg
            weight_le_one := x.weight_le_one
            weight_eq_zero_iff := by rw [x.weight_eq_zero_iff, Option.map_eq_none_iff] }
        have hcw : combWeight (w.map g) = combWeight w := combWeight_map w g
        have hcf : combFinsupp (w.map g) = (combFinsupp w).mapDomain f := by
          rw [combFinsupp_map, combFinsupp, Finsupp.sum, Finsupp.sum, Finsupp.mapDomain_finsetSum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finsupp.mapDomain_smul, weightedFinsupp_map_aux]
        by_cases hw : combWeight w = 0
        · have hw' : combWeight (w.map g) = 0 := hcw.trans hw
          exact PointedConvex.ext (hw.trans hw'.symm) (by
            change (ofOption (combWeight w) _ _ _).val.map f =
              (ofOption (combWeight (w.map g)) _ _ _).val
            rw [ofOption_val_of_eq_zero _ _ _ hw, Option.map_none,
              ofOption_val_of_eq_zero _ _ _ hw'])
        · have hw' : combWeight (w.map g) ≠ 0 := hcw.symm ▸ hw
          have hnorm : normalizedSimplex (w.map g) hw' = (normalizedSimplex w hw).map f := by
            ext : 1
            rw [weights_normalizedSimplex, hcw, hcf, StdSimplex.weights_map,
              weights_normalizedSimplex, Finsupp.mapDomain_smul]
          exact PointedConvex.ext hcw.symm (by
            change (ofOption (combWeight w) _ _ _).val.map f =
              (ofOption (combWeight (w.map g)) _ _ _).val
            rw [ofOption_val_of_ne_zero _ _ _ hw, Option.map_some,
              ofOption_val_of_ne_zero _ _ _ hw', hnorm, f.isAffineMap.map_sConvexComb]) }

@[simp, grind =]
theorem map_weight {B : Type v} [ConvexSpace ℝ A] [ConvexSpace ℝ B]
    (f : ConvexSpace.AffineMap ℝ A B) (x : PointedConvex A) :
    (PointedConvex.map f x).weight = x.weight := by rfl

@[simp, grind =]
theorem map_val {B : Type v} [ConvexSpace ℝ A] [ConvexSpace ℝ B]
    (f : ConvexSpace.AffineMap ℝ A B) (x : PointedConvex A) :
    (PointedConvex.map f x).val = x.val.map f := by rfl

@[simp]
theorem map_zero {B : Type v} [ConvexSpace ℝ A] [ConvexSpace ℝ B]
    (f : ConvexSpace.AffineMap ℝ A B) : PointedConvex.map f zero = zero :=
  PointedConvex.ext rfl rfl

@[simp]
theorem map_ofOne {B : Type v} [ConvexSpace ℝ A] [ConvexSpace ℝ B]
    (f : ConvexSpace.AffineMap ℝ A B) (a : A) :
    PointedConvex.map f (ofOne a) = ofOne (f a) :=
  PointedConvex.ext rfl rfl

@[simp]
theorem map_id [ConvexSpace ℝ A] :
    PointedConvex.map (ConvexSpace.AffineMap.id (R := ℝ) A) =
      ConvexSpace.AffineMap.id (R := ℝ) (PointedConvex A) := by
  apply ConvexSpace.AffineMap.ext
  funext x
  refine PointedConvex.ext rfl ?_
  rw [map_val, ConvexSpace.AffineMap.id_apply]
  change Option.map id x.val = x.val
  simp

theorem map_comp {B : Type v} {C : Type w}
    [ConvexSpace ℝ A] [ConvexSpace ℝ B] [ConvexSpace ℝ C]
    (g : ConvexSpace.AffineMap ℝ B C) (f : ConvexSpace.AffineMap ℝ A B) :
    PointedConvex.map (g.comp f) = (PointedConvex.map g).comp (PointedConvex.map f) := by
  apply ConvexSpace.AffineMap.ext
  funext x
  exact PointedConvex.ext rfl (by simp [Option.map_map])

end ConvexStructure

end PointedConvex

/-! ### 2. Finite Join (Coproduct in $\mathbf{Conv}$) -/

/-- The finite join (coproduct in $\mathbf{Conv}$) $\bigstar_{i \in \iota} A_i$ of a finite
family of real convex spaces: tuples $(\langle \lambda_i, a_i \rangle)_{i \in \iota} \in
\prod_i (A_i)_\bullet$ whose weights sum to $1$. -/
@[ext]
structure ConvexJoin {ι : Type u} [Fintype ι] (A : ι → Type v) where
  /-- Component in $(A_i)_\bullet$ for each $i \in \iota$. -/
  comp : ∀ i : ι, PointedConvex (A i)
  /-- Normalization $\sum_{i \in \iota} \lambda_i = 1$. -/
  sum_weights : ∑ i : ι, (comp i).weight = 1

namespace ConvexJoin

section ActiveSimplex

variable {ι : Type u} [Fintype ι] {A : ι → Type v}

private lemma sum_subtype_eq_sum_dite {M : Type*} [AddCommMonoid M]
    (p : ι → Prop) [DecidablePred p] (f : ∀ i : ι, p i → M) :
    (∑ s : {i : ι // p i}, f s.1 s.2) = ∑ i : ι, if h : p i then f i h else 0 := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p]
  have h0 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ p i), (if h : p i then f i h else 0) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [(Finset.mem_filter.1 hi).2]
  rw [h0, add_zero]
  refine Finset.sum_nbij Subtype.val
    (fun s _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, s.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.1 hi).2⟩, Finset.mem_univ _, rfl⟩)
    (fun s _ ↦ by simp [s.2])

/-- The probability distribution of nonzero component weights of $x \in \bigstar_i A_i$,
supported on $\{i \in \iota \mid (x_i).\mathrm{val}.\mathrm{isSome}\}$. -/
noncomputable def activeSimplex (x : ConvexJoin A) :
    StdSimplex ℝ {i : ι // (x.comp i).val.isSome} where
  weights :=
    Finsupp.onFinset Finset.univ (fun s ↦ (x.comp s.1).weight) (fun _ _ ↦ Finset.mem_univ _)
  nonneg s := (x.comp s.1).weight_nonneg
  total := by
    classical
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    change ∑ s : {i : ι // (x.comp i).val.isSome}, (x.comp s.1).weight = 1
    rw [sum_subtype_eq_sum_dite (fun i ↦ (x.comp i).val.isSome) (fun i _ ↦ (x.comp i).weight),
      ← x.sum_weights]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · rfl
    · symm
      by_contra hne
      exact hi ((x.comp i).weight_ne_zero_iff.1 hne)

@[simp, grind =]
theorem activeSimplex_weights_apply (x : ConvexJoin A)
    (s : {i : ι // (x.comp i).val.isSome}) :
    (activeSimplex x).weights s = (x.comp s.1).weight := by rfl

end ActiveSimplex

section ConvexStructure

variable {ι : Type u} [Fintype ι] {A : ι → Type v} [∀ i, ConvexSpace ℝ (A i)]

/-- Componentwise real convex space structure on the finite join $\bigstar_{i \in \iota} A_i$. -/
noncomputable instance instConvexSpace : ConvexSpace ℝ (ConvexJoin A) where
  sConvexComb w :=
    { comp := fun i ↦ iConvexComb w (fun x ↦ x.comp i)
      sum_weights := by
        simp only [PointedConvex.weight_iConvexComb, Finsupp.sum]
        rw [Finset.sum_comm]
        have hinner : ∀ x ∈ w.weights.support,
            ∑ i : ι, w.weights x * (x.comp i).weight = w.weights x := fun x _ ↦ by
          rw [← Finset.mul_sum, x.sum_weights, mul_one]
        rw [Finset.sum_congr rfl hinner]
        exact w.total }
  sConvexComb_single x := by
    apply ConvexJoin.ext
    funext i
    exact iConvexComb_single x (fun y : ConvexJoin A ↦ y.comp i)
  assoc f := by
    apply ConvexJoin.ext
    funext i
    dsimp
    rw [iConvexComb_map]
    exact (iConvexComb_assoc f (fun w ↦ w) (fun x : ConvexJoin A ↦ x.comp i)).trans
      (by rw [iConvexComb_id']; rfl)

@[simp, grind =]
theorem comp_sConvexComb (w : StdSimplex ℝ (ConvexJoin A)) (i : ι) :
    (ConvexSpace.sConvexComb w).comp i = iConvexComb w (fun x ↦ x.comp i) := by rfl

@[simp, grind =]
theorem comp_iConvexComb {κ : Type*} (w : StdSimplex ℝ κ) (f : κ → ConvexJoin A) (i : ι) :
    (iConvexComb w f).comp i = iConvexComb w (fun k ↦ (f k).comp i) := by
  change (ConvexSpace.sConvexComb (w.map f)).comp i = _
  rw [comp_sConvexComb, iConvexComb_map]

@[simp, grind =]
theorem comp_convexCombPair (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    (x y : ConvexJoin A) (i : ι) :
    (convexCombPair s t hs ht hst x y).comp i =
      convexCombPair s t hs ht hst (x.comp i) (y.comp i) := by
  rw [convexCombPair, comp_sConvexComb, ← sConvexComb_map, StdSimplex.map_duple]
  rfl

/-- Canonical coproduct inclusion $\kappa_i \colon A_i \to \bigstar_{j \in \iota} A_j$ sending
$a \in A_i$ to $(\langle 0, \bullet \rangle, \dots, \langle 1, a \rangle, \dots,
\langle 0, \bullet \rangle)$. -/
noncomputable def kappa [DecidableEq ι] (A : ι → Type v) [∀ i, ConvexSpace ℝ (A i)] (i : ι) :
    ConvexSpace.AffineMap ℝ (A i) (ConvexJoin A) where
  toFun a :=
    { comp := fun j ↦ if h : i = j then h ▸ PointedConvex.ofOne a else PointedConvex.zero
      sum_weights := by
        have hterm : ∀ j : ι,
            (if h : i = j then h ▸ PointedConvex.ofOne a else PointedConvex.zero).weight =
              if i = j then (1 : ℝ) else 0 := fun j ↦ by
          split_ifs with h
          · subst h; rfl
          · rfl
        simp [hterm] }
  isAffineMap_toFun :=
    { map_sConvexComb := fun w ↦ by
        apply ConvexJoin.ext
        funext j
        rw [comp_sConvexComb, iConvexComb_map]
        by_cases h : i = j
        · subst h
          simp only [↓reduceDIte]
          exact PointedConvex.ofOne_sConvexComb w
        · simp [h] }

@[simp, grind =]
theorem comp_kappa_self [DecidableEq ι] (i : ι) (a : A i) :
    (kappa A i a).comp i = PointedConvex.ofOne a := by
  change (if h : i = i then h ▸ PointedConvex.ofOne a else PointedConvex.zero) = _
  simp

@[simp, grind =]
theorem comp_kappa_ne [DecidableEq ι] {i j : ι} (hji : j ≠ i) (a : A i) :
    (kappa A i a).comp j = PointedConvex.zero := by
  change (if h : i = j then h ▸ PointedConvex.ofOne a else PointedConvex.zero) = _
  have hij : i ≠ j := hji.symm
  simp [hij]

theorem kappa_injective [DecidableEq ι] (i : ι) : Function.Injective (kappa A i) := by
  intro a b h
  have hc := congrArg (fun x : ConvexJoin A ↦ x.comp i) h
  rw [comp_kappa_self, comp_kappa_self] at hc
  exact PointedConvex.ofOne_injective hc

/-- Every $x \in \bigstar_{i \in \iota} A_i$ decomposes as the convex combination of its active
components $\kappa_i(a_i)$ weighted by `activeSimplex x`. -/
theorem eq_iConvexComb_kappa [DecidableEq ι] (x : ConvexJoin A) :
    x = iConvexComb (activeSimplex x) (fun s ↦ kappa A s.1 ((x.comp s.1).val.get s.2)) := by
  apply ConvexJoin.ext
  funext j
  rw [comp_iConvexComb]
  by_cases hj : (x.comp j).val.isSome
  · let s₀ : {i : ι // (x.comp i).val.isSome} := ⟨j, hj⟩
    rw [PointedConvex.iConvexComb_single_ofOne (activeSimplex x) _ s₀ ((x.comp j).val.get hj)
      (comp_kappa_self j _) (fun s hs _ ↦ comp_kappa_ne (fun h ↦ hs (Subtype.ext h.symm)) _)]
    have hj_ne : (activeSimplex x).weights s₀ ≠ 0 := (x.comp j).weight_ne_zero_iff.2 hj
    exact PointedConvex.ext rfl (by
      rw [PointedConvex.ofOption_val_of_ne_zero _ _ _ hj_ne, Option.some_get])
  · have hzero : (x.comp j).weight = 0 := by
      by_contra hne
      exact hj ((x.comp j).weight_ne_zero_iff.1 hne)
    rw [PointedConvex.eq_zero_of_weight_eq_zero hzero]
    exact (PointedConvex.iConvexComb_eq_zero_of_forall_zero (activeSimplex x) _
      (fun s _ ↦ comp_kappa_ne (fun h ↦ hj (by rw [h]; exact s.2)) _)).symm

/-! #### Coproduct Universal Property -/

private noncomputable def descFun {B : Type w} [ConvexSpace ℝ B]
    (f : ∀ i : ι, ConvexSpace.AffineMap ℝ (A i) B) (x : ConvexJoin A) : B :=
  iConvexComb (activeSimplex x) (fun s ↦ f s.1 ((x.comp s.1).val.get s.2))

private lemma descFun_map_weights_eq {B : Type w} [ConvexSpace ℝ B]
    (f : ∀ i : ι, ConvexSpace.AffineMap ℝ (A i) B) (x : ConvexJoin A) :
    ((activeSimplex x).map (fun s ↦ f s.1 ((x.comp s.1).val.get s.2))).weights =
      ∑ i : ι, (PointedConvex.weightedFinsupp (x.comp i)).mapDomain (f i) := by
  classical
  rw [StdSimplex.weights_map, Finsupp.mapDomain,
    Finsupp.sum_fintype _ _ (fun _ ↦ Finsupp.single_zero _)]
  simp only [activeSimplex_weights_apply]
  rw [sum_subtype_eq_sum_dite (fun i ↦ (x.comp i).val.isSome)
    (fun i hi ↦ Finsupp.single (f i ((x.comp i).val.get hi)) ((x.comp i).weight))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi
  · set a := (x.comp i).val.get hi
    have hval : (x.comp i).val = some a := (Option.some_get hi).symm
    rw [PointedConvex.weightedFinsupp, hval]
    simp
  · have hval : (x.comp i).val = none := Option.not_isSome_iff_eq_none.1 hi
    rw [PointedConvex.weightedFinsupp, hval]
    simp

private lemma isAffineMap_descFun {B : Type w} [ConvexSpace ℝ B]
    (f : ∀ i : ι, ConvexSpace.AffineMap ℝ (A i) B) : IsAffineMap ℝ (descFun f) where
  map_sConvexComb w := by
    classical
    let y : ConvexJoin A := ConvexSpace.sConvexComb w
    let g_i : ∀ i : ι, StdSimplex ℝ (PointedConvex (A i)) := fun i ↦ w.map (fun x ↦ x.comp i)
    have hcw_y : ∀ i : ι, PointedConvex.combWeight (g_i i) = (y.comp i).weight := fun _ ↦ rfl
    let lhsInner : {i : ι // (y.comp i).val.isSome} → StdSimplex ℝ B := fun s ↦
      (PointedConvex.normalizedSimplex (g_i s.1)
        ((hcw_y s.1).symm ▸ (y.comp s.1).weight_ne_zero_iff.2 s.2)).map (f s.1)
    let rhsInner : ConvexJoin A → StdSimplex ℝ B := fun x ↦
      (activeSimplex x).map (fun s ↦ f s.1 ((x.comp s.1).val.get s.2))
    have hlhs : descFun f y = ConvexSpace.sConvexComb (iConvexComb (activeSimplex y) lhsInner) := by
      rw [descFun]
      have harg : (fun s : {i : ι // (y.comp i).val.isSome} ↦ f s.1 ((y.comp s.1).val.get s.2)) =
          fun s ↦ iConvexComb (lhsInner s) id := by
        funext s
        have hs_ne : PointedConvex.combWeight (g_i s.1) ≠ 0 :=
          (hcw_y s.1).symm ▸ (y.comp s.1).weight_ne_zero_iff.2 s.2
        have hget : (y.comp s.1).val.get s.2 =
            ConvexSpace.sConvexComb (PointedConvex.normalizedSimplex (g_i s.1) hs_ne) := by
          apply Option.some.inj
          rw [Option.some_get]
          exact PointedConvex.ofOption_val_of_ne_zero _ _ _ hs_ne
        rw [hget, (f s.1).isAffineMap.map_sConvexComb, iConvexComb_id]
      rw [harg, iConvexComb_assoc, iConvexComb_id]
    have hrhs : ConvexSpace.sConvexComb (w.map (descFun f)) =
        ConvexSpace.sConvexComb (iConvexComb w rhsInner) := by
      rw [sConvexComb_map]
      have harg : descFun f = fun x ↦ iConvexComb (rhsInner x) id := by
        funext x; rw [descFun, iConvexComb_id, sConvexComb_map]
      rw [harg, iConvexComb_assoc, iConvexComb_id]
    rw [hlhs, hrhs]
    congr 1
    ext : 1
    have hlhs_w : (iConvexComb (activeSimplex y) lhsInner).weights =
        ∑ i : ι, (PointedConvex.combFinsupp (g_i i)).mapDomain (f i) := by
      rw [iConvexComb, StdSimplex.weights_sConvexComb, StdSimplex.weights_map,
        Finsupp.sum_mapDomain_index (fun d ↦ zero_smul ℝ d.weights)
          (fun d r₁ r₂ ↦ add_smul r₁ r₂ d.weights),
        Finsupp.sum_fintype _ _ (fun s ↦ zero_smul ℝ (lhsInner s).weights)]
      simp only [activeSimplex_weights_apply]
      rw [sum_subtype_eq_sum_dite (fun i ↦ (y.comp i).val.isSome)
        (fun i hi ↦ (y.comp i).weight • (lhsInner ⟨i, hi⟩).weights)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hi
      · have hi_ne : PointedConvex.combWeight (g_i i) ≠ 0 :=
          (hcw_y i).symm ▸ (y.comp i).weight_ne_zero_iff.2 hi
        dsimp only [lhsInner]
        rw [StdSimplex.weights_map, PointedConvex.weights_normalizedSimplex, Finsupp.mapDomain_smul,
          smul_smul, ← hcw_y i, mul_inv_cancel₀ hi_ne, one_smul]
      · have hi_zero : PointedConvex.combWeight (g_i i) = 0 := by
          by_contra hne
          exact hi ((y.comp i).weight_ne_zero_iff.1 hne)
        rw [PointedConvex.combFinsupp_eq_zero_of_combWeight_eq_zero hi_zero,
          Finsupp.mapDomain_zero]
    have hrhs_w : (iConvexComb w rhsInner).weights =
        ∑ i : ι, (PointedConvex.combFinsupp (g_i i)).mapDomain (f i) := by
      rw [iConvexComb, StdSimplex.weights_sConvexComb, StdSimplex.weights_map,
        Finsupp.sum_mapDomain_index (fun d ↦ zero_smul ℝ d.weights)
          (fun d r₁ r₂ ↦ add_smul r₁ r₂ d.weights)]
      have hstep : (w.weights.sum fun x r ↦ r • (rhsInner x).weights) =
          w.weights.sum (fun x r ↦
            ∑ i : ι, r • (PointedConvex.weightedFinsupp (x.comp i)).mapDomain (f i)) := by
        refine Finsupp.sum_congr fun x _ ↦ ?_
        rw [descFun_map_weights_eq f x, Finset.smul_sum]
      rw [hstep, Finsupp.sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [PointedConvex.combFinsupp_map, Finsupp.sum, Finsupp.mapDomain_finsetSum]
      exact Finset.sum_congr rfl fun x _ ↦ (Finsupp.mapDomain_smul _ _).symm
    rw [hlhs_w, hrhs_w]

/-- Universal coproduct equivalence for the finite join: affine maps out of
$\bigstar_{i \in \iota} A_i$ correspond bijectively to families of affine maps
$f_i \colon A_i \to B$. -/
noncomputable def desc [DecidableEq ι] {B : Type w} [ConvexSpace ℝ B] :
    (∀ i : ι, ConvexSpace.AffineMap ℝ (A i) B) ≃ ConvexSpace.AffineMap ℝ (ConvexJoin A) B where
  toFun f := ⟨descFun f, isAffineMap_descFun f⟩
  invFun g i := g.comp (kappa A i)
  left_inv f := by
    funext i
    ext a
    change iConvexComb (activeSimplex (kappa A i a))
      (fun s ↦ f s.1 (((kappa A i a).comp s.1).val.get s.2)) = f i a
    have hsi : ((kappa A i a).comp i).val.isSome := by simp
    let s₀ : {j : ι // ((kappa A i a).comp j).val.isSome} := ⟨i, hsi⟩
    have hsingle : activeSimplex (kappa A i a) = StdSimplex.single s₀ := by
      ext s
      rw [activeSimplex_weights_apply, StdSimplex.weights_single]
      by_cases hs : s = s₀
      · subst hs; simp [s₀]
      · rw [comp_kappa_ne (fun h ↦ hs (Subtype.ext h)), PointedConvex.zero_weight,
          Finsupp.single_eq_of_ne hs]
    rw [hsingle, iConvexComb_single]
    change f i (((kappa A i a).comp i).val.get hsi) = f i a
    congr 1
    apply Option.some.inj
    rw [Option.some_get, comp_kappa_self, PointedConvex.ofOne_val]
  right_inv g := by
    ext x
    change iConvexComb (activeSimplex x)
      (fun s ↦ g (kappa A s.1 ((x.comp s.1).val.get s.2))) = g x
    conv_rhs => rw [eq_iConvexComb_kappa x]
    rw [g.isAffineMap.map_iConvexComb]
    rfl

theorem desc_apply [DecidableEq ι] {B : Type w} [ConvexSpace ℝ B]
    (f : ∀ i : ι, ConvexSpace.AffineMap ℝ (A i) B) (x : ConvexJoin A) :
    desc f x = iConvexComb (activeSimplex x) (fun s ↦ f s.1 ((x.comp s.1).val.get s.2)) := by
  rfl

@[simp]
theorem desc_kappa [DecidableEq ι] {B : Type w} [ConvexSpace ℝ B]
    (f : ∀ i : ι, ConvexSpace.AffineMap ℝ (A i) B) (i : ι) :
    (desc f).comp (kappa A i) = f i :=
  congrFun (desc.left_inv f) i

@[simp, grind =]
theorem desc_kappa_apply [DecidableEq ι] {B : Type w} [ConvexSpace ℝ B]
    (f : ∀ i : ι, ConvexSpace.AffineMap ℝ (A i) B) (i : ι) (a : A i) :
    desc f (kappa A i a) = f i a :=
  DFunLike.congr_fun (desc_kappa f i) a

/-- Uniqueness of affine maps out of a finite join. -/
theorem desc_unique [DecidableEq ι] {B : Type w} [ConvexSpace ℝ B]
    {f g : ConvexSpace.AffineMap ℝ (ConvexJoin A) B} :
    f = g ↔ ∀ i : ι, f.comp (kappa A i) = g.comp (kappa A i) := by
  constructor
  · rintro rfl _; rfl
  · intro h; exact desc.symm.injective (funext h)

/-! #### Functoriality and Equivalence Preservation -/

/-- Functorial action $\bigstar_i f_i \colon \bigstar_i A_i \to \bigstar_i B_i$ acting
componentwise via $(f_i)_\bullet$. -/
noncomputable def map {B : ι → Type w} [∀ i, ConvexSpace ℝ (B i)]
    (f : ∀ i : ι, ConvexSpace.AffineMap ℝ (A i) (B i)) :
    ConvexSpace.AffineMap ℝ (ConvexJoin A) (ConvexJoin B) where
  toFun x := ⟨fun i ↦ PointedConvex.map (f i) (x.comp i), x.sum_weights⟩
  isAffineMap_toFun :=
    { map_sConvexComb := fun w ↦ by
        apply ConvexJoin.ext
        funext i
        rw [comp_sConvexComb, iConvexComb_map]
        exact (PointedConvex.map (f i)).isAffineMap.map_iConvexComb w (fun x ↦ x.comp i) }

@[simp, grind =]
theorem comp_map_apply {B : ι → Type w} [∀ i, ConvexSpace ℝ (B i)]
    (f : ∀ i : ι, ConvexSpace.AffineMap ℝ (A i) (B i)) (x : ConvexJoin A) (i : ι) :
    (map f x).comp i = PointedConvex.map (f i) (x.comp i) := by rfl

@[simp]
theorem map_comp_kappa [DecidableEq ι] {B : ι → Type w} [∀ i, ConvexSpace ℝ (B i)]
    (f : ∀ i : ι, ConvexSpace.AffineMap ℝ (A i) (B i)) (i : ι) :
    (map f).comp (kappa A i) = (kappa B i).comp (f i) := by
  apply ConvexSpace.AffineMap.ext
  funext a
  apply ConvexJoin.ext
  funext j
  change PointedConvex.map (f j) ((kappa A i a).comp j) = (kappa B i (f i a)).comp j
  by_cases h : j = i
  · subst h; rw [comp_kappa_self, comp_kappa_self, PointedConvex.map_ofOne]
  · rw [comp_kappa_ne h, comp_kappa_ne h, PointedConvex.map_zero]

@[simp, grind =]
theorem map_kappa_apply [DecidableEq ι] {B : ι → Type w} [∀ i, ConvexSpace ℝ (B i)]
    (f : ∀ i : ι, ConvexSpace.AffineMap ℝ (A i) (B i)) (i : ι) (a : A i) :
    map f (kappa A i a) = kappa B i (f i a) :=
  DFunLike.congr_fun (map_comp_kappa f i) a

theorem map_eq_desc [DecidableEq ι] {B : ι → Type w} [∀ i, ConvexSpace ℝ (B i)]
    (f : ∀ i : ι, ConvexSpace.AffineMap ℝ (A i) (B i)) :
    map f = desc (fun i ↦ (kappa B i).comp (f i)) := by
  rw [desc_unique]
  intro i
  rw [map_comp_kappa, desc_kappa]

@[simp]
theorem map_id :
    map (fun i ↦ ConvexSpace.AffineMap.id (R := ℝ) (A i)) =
      ConvexSpace.AffineMap.id (R := ℝ) (ConvexJoin A) := by
  apply ConvexSpace.AffineMap.ext
  funext x
  apply ConvexJoin.ext
  funext i
  rw [comp_map_apply, PointedConvex.map_id]
  rfl

theorem map_comp {B : ι → Type w} {C : ι → Type*}
    [∀ i, ConvexSpace ℝ (B i)] [∀ i, ConvexSpace ℝ (C i)]
    (g : ∀ i : ι, ConvexSpace.AffineMap ℝ (B i) (C i))
    (f : ∀ i : ι, ConvexSpace.AffineMap ℝ (A i) (B i)) :
    map (fun i ↦ (g i).comp (f i)) = (map g).comp (map f) := by
  apply ConvexSpace.AffineMap.ext
  funext x
  apply ConvexJoin.ext
  funext i
  rw [comp_map_apply, PointedConvex.map_comp]
  rfl

/-- Componentwise convex equivalence $\bigstar_i A_i \cong \bigstar_i B_i$ induced by a family of
convex equivalences $e_i \colon A_i \cong B_i$. -/
noncomputable def congr {B : ι → Type w} [∀ i, ConvexSpace ℝ (B i)]
    (e : ∀ i : ι, ConvexEquiv (A i) (B i)) : ConvexEquiv (ConvexJoin A) (ConvexJoin B) where
  toFun := map (fun i ↦ (e i).toAffineMap)
  invFun := map (fun i ↦ (e i).symm.toAffineMap)
  left_inv x := by
    apply ConvexJoin.ext
    funext i
    refine PointedConvex.ext rfl ?_
    change ((x.comp i).val.map (e i).toAffineMap).map (e i).symm.toAffineMap = (x.comp i).val
    cases (x.comp i).val <;> simp
  right_inv y := by
    apply ConvexJoin.ext
    funext i
    refine PointedConvex.ext rfl ?_
    change ((y.comp i).val.map (e i).symm.toAffineMap).map (e i).toAffineMap = (y.comp i).val
    cases (y.comp i).val <;> simp
  isAffineMap_toFun := (map (fun i ↦ (e i).toAffineMap)).isAffineMap

@[simp, grind =]
theorem comp_congr_apply {B : ι → Type w} [∀ i, ConvexSpace ℝ (B i)]
    (e : ∀ i : ι, ConvexEquiv (A i) (B i)) (x : ConvexJoin A) (i : ι) :
    (congr e x).comp i = PointedConvex.map (e i).toAffineMap (x.comp i) := by rfl

@[simp]
theorem congr_kappa [DecidableEq ι] {B : ι → Type w} [∀ i, ConvexSpace ℝ (B i)]
    (e : ∀ i : ι, ConvexEquiv (A i) (B i)) (i : ι) (a : A i) :
    congr e (kappa A i a) = kappa B i (e i a) := by
  have h := map_kappa_apply (fun j ↦ (e j).toAffineMap) i a
  rw [ConvexEquiv.toAffineMap_apply] at h
  exact h

@[simp]
theorem congr_symm {B : ι → Type w} [∀ i, ConvexSpace ℝ (B i)]
    (e : ∀ i : ι, ConvexEquiv (A i) (B i)) :
    (congr e).symm = congr (fun i ↦ (e i).symm) := by
  apply DFunLike.ext
  intro y
  apply (congr e).toEquiv.injective
  change (congr e) ((congr e).symm y) = (congr e) (congr (fun i ↦ (e i).symm) y)
  rw [ConvexEquiv.apply_symm_apply']
  apply ConvexJoin.ext
  funext i
  refine PointedConvex.ext rfl ?_
  rw [comp_congr_apply, PointedConvex.map_val, comp_congr_apply, PointedConvex.map_val]
  cases (y.comp i).val <;> simp

end ConvexStructure

end ConvexJoin

/-! ### 3. Vertices of the Finite Join (Proposition 3.3) -/

section Vertices

variable {ι : Type u} [Fintype ι] [DecidableEq ι]
  {A : ι → Type v} [∀ i, ConvexSpace ℝ (A i)]

/-- An embedded element $\kappa_i(a) \in \bigstar_{j \in \iota} A_j$ is a vertex if and only if
$a$ is a vertex of $A_i$. -/
theorem isVertex_convexJoin_kappa_iff (i : ι) (a : A i) :
    IsVertex (ConvexJoin.kappa A i a) ↔ IsVertex a := by
  constructor
  · exact IsVertex.of_injective_affineMap (ConvexJoin.kappa A i) (ConvexJoin.kappa_injective i)
  · intro ha
    rw [isVertex_iff] at ha ⊢
    intro b c t ht0 ht1 h
    have h1mt : 0 < 1 - t := sub_pos.2 ht1
    have hw_i := congrArg (fun x : ConvexJoin A ↦ (x.comp i).weight) h
    rw [ConvexJoin.comp_kappa_self, PointedConvex.ofOne_weight,
      ConvexJoin.comp_convexCombPair, PointedConvex.weight_convexCombPair] at hw_i
    have hbi_one : (b.comp i).weight = 1 := by
      nlinarith [(b.comp i).weight_le_one, (c.comp i).weight_le_one]
    have hci_one : (c.comp i).weight = 1 := by
      nlinarith [(b.comp i).weight_le_one, (c.comp i).weight_le_one]
    apply ConvexJoin.ext
    funext j
    by_cases hji : j = i
    · subst hji
      have hb_eq : b.comp j = PointedConvex.ofOne ((b.comp j).get (hbi_one.symm ▸ one_ne_zero)) :=
        PointedConvex.eq_ofOne_of_weight_eq_one hbi_one
      have hc_eq : c.comp j = PointedConvex.ofOne ((c.comp j).get (hci_one.symm ▸ one_ne_zero)) :=
        PointedConvex.eq_ofOne_of_weight_eq_one hci_one
      have hcomp := congrArg (fun x : ConvexJoin A ↦ x.comp j) h
      rw [ConvexJoin.comp_kappa_self, ConvexJoin.comp_convexCombPair, hb_eq, hc_eq,
        ← PointedConvex.ofOne_convexCombPair] at hcomp
      rw [hb_eq, hc_eq, ha _ _ t ht0 ht1 (PointedConvex.ofOne_injective hcomp)]
    · have hw := congrArg (fun x : ConvexJoin A ↦ (x.comp j).weight) h
      rw [ConvexJoin.comp_kappa_ne hji, PointedConvex.zero_weight,
        ConvexJoin.comp_convexCombPair, PointedConvex.weight_convexCombPair] at hw
      have hbj : (b.comp j).weight = 0 := by
        nlinarith [(b.comp j).weight_nonneg, (c.comp j).weight_nonneg]
      have hcj : (c.comp j).weight = 0 := by
        nlinarith [(b.comp j).weight_nonneg, (c.comp j).weight_nonneg]
      exact (PointedConvex.eq_zero_of_weight_eq_zero hbj).trans
        (PointedConvex.eq_zero_of_weight_eq_zero hcj).symm

/-- Characterization of vertices of a finite join: $x \in \bigstar_{i \in \iota} A_i$ is a vertex
if and only if $x = \kappa_i(a)$ for some $i \in \iota$ and some vertex $a \in A_i$. -/
theorem isVertex_convexJoin_iff (x : ConvexJoin A) :
    IsVertex x ↔ ∃ (i : ι) (a : A i), IsVertex a ∧ x = ConvexJoin.kappa A i a := by
  constructor
  · intro hx
    obtain ⟨s₀, hs₀⟩ := (ConvexJoin.activeSimplex x).support_weights_nonempty
    let i₀ : ι := s₀.1
    let a₀ : A i₀ := (x.comp i₀).val.get s₀.2
    let t : ℝ := (x.comp i₀).weight
    have ht_ne : t ≠ 0 := Finsupp.mem_support_iff.1 hs₀
    have ht0 : 0 < t := lt_of_le_of_ne (x.comp i₀).weight_nonneg (Ne.symm ht_ne)
    by_cases ht1_eq : t = 1
    · have hx_eq : x = ConvexJoin.kappa A i₀ a₀ := by
        apply ConvexJoin.ext
        funext j
        by_cases hji : j = i₀
        · subst hji
          rw [ConvexJoin.comp_kappa_self]
          exact PointedConvex.ext ht1_eq (Option.some_get s₀.2).symm
        · rw [ConvexJoin.comp_kappa_ne hji]
          apply PointedConvex.eq_zero_of_weight_eq_zero
          have hpair := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ ({i₀, j} : Finset ι))
            (fun k _ _ ↦ (x.comp k).weight_nonneg)
          rw [Finset.sum_pair (Ne.symm hji), x.sum_weights] at hpair
          linarith [(x.comp j).weight_nonneg]
      exact ⟨i₀, a₀, (isVertex_convexJoin_kappa_iff i₀ a₀).1 (hx_eq ▸ hx), hx_eq⟩
    · have ht1 : t < 1 := lt_of_le_of_ne (x.comp i₀).weight_le_one ht1_eq
      have h1mt : 0 < 1 - t := sub_pos.2 ht1
      have hle_rem : ∀ j : ι, j ≠ i₀ → (x.comp j).weight ≤ 1 - t := fun j hji ↦ by
        have hle := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ ({i₀, j} : Finset ι))
          (fun k _ _ ↦ (x.comp k).weight_nonneg)
        rw [Finset.sum_pair (Ne.symm hji), x.sum_weights] at hle
        linarith
      let y : ConvexJoin A :=
        { comp := fun j ↦
            if hji : j = i₀ then PointedConvex.zero
            else PointedConvex.ofOption ((1 - t)⁻¹ * (x.comp j).weight)
              (mul_nonneg (inv_nonneg.2 h1mt.le) (x.comp j).weight_nonneg)
              (by rw [inv_mul_le_iff₀ h1mt, mul_one]; exact hle_rem j hji)
              (fun hne ↦ (x.comp j).get (right_ne_zero_of_mul hne))
          sum_weights := by
            have hadd := Finset.add_sum_erase Finset.univ (fun j : ι ↦ (x.comp j).weight)
              (Finset.mem_univ i₀)
            rw [x.sum_weights] at hadd
            have hrem : ∑ j ∈ Finset.univ.erase i₀, (x.comp j).weight = 1 - t := by linarith
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
            have h0 : (if hji : i₀ = i₀ then PointedConvex.zero
                else PointedConvex.ofOption ((1 - t)⁻¹ * (x.comp i₀).weight)
                  (mul_nonneg (inv_nonneg.2 h1mt.le) (x.comp i₀).weight_nonneg)
                  (by rw [inv_mul_le_iff₀ h1mt, mul_one]; exact hle_rem i₀ hji)
                  (fun hne ↦ (x.comp i₀).get (right_ne_zero_of_mul hne))).weight = 0 := by simp
            rw [h0, zero_add]
            have hcongr : ∀ j ∈ Finset.univ.erase i₀,
                (if hji : j = i₀ then PointedConvex.zero
                  else PointedConvex.ofOption ((1 - t)⁻¹ * (x.comp j).weight)
                    (mul_nonneg (inv_nonneg.2 h1mt.le) (x.comp j).weight_nonneg)
                    (by rw [inv_mul_le_iff₀ h1mt, mul_one]; exact hle_rem j hji)
                    (fun hne ↦ (x.comp j).get (right_ne_zero_of_mul hne))).weight =
                  (1 - t)⁻¹ * (x.comp j).weight := fun j hj ↦ by
              have hne : j ≠ i₀ := Finset.ne_of_mem_erase hj
              simp [hne]
            rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, hrem, inv_mul_cancel₀ h1mt.ne'] }
      have hx_comb : x = convexCombPair t (1 - t) ht0.le h1mt.le
          (add_sub_cancel t 1) (ConvexJoin.kappa A i₀ a₀) y := by
        apply ConvexJoin.ext
        funext j
        rw [ConvexJoin.comp_convexCombPair]
        by_cases hji : j = i₀
        · subst hji
          rw [ConvexJoin.comp_kappa_self]
          have hyj : y.comp i₀ = PointedConvex.zero := by simp [y]
          rw [hyj, PointedConvex.convexCombPair_zero_right]
          have hmul_ne : t * (PointedConvex.ofOne a₀).weight ≠ 0 := by
            rw [PointedConvex.ofOne_weight, mul_one]; exact ht_ne
          exact PointedConvex.ext (by simp [t]) (by
            rw [PointedConvex.ofOption_val_of_ne_zero _ _ _ hmul_ne, PointedConvex.get_ofOne]
            exact (Option.some_get s₀.2).symm)
        · rw [ConvexJoin.comp_kappa_ne hji, PointedConvex.convexCombPair_zero_left]
          have hy_w : (1 - t) * (y.comp j).weight = (x.comp j).weight := by
            simp only [y, hji, ↓reduceDIte, PointedConvex.ofOption_weight, ← mul_assoc,
              mul_inv_cancel₀ h1mt.ne', one_mul]
          refine PointedConvex.ext hy_w.symm ?_
          by_cases hxj : (x.comp j).weight = 0
          · rw [PointedConvex.ofOption_val_of_eq_zero _ _ _ (hy_w.trans hxj),
              (x.comp j).weight_eq_zero_iff.1 hxj]
          · have hy_wne : (1 - t) * (y.comp j).weight ≠ 0 := by rwa [hy_w]
            rw [PointedConvex.ofOption_val_of_ne_zero _ _ _ hy_wne,
              PointedConvex.val_eq_some_get (x.comp j) hxj]
            congr 1
            apply Option.some.inj
            rw [← PointedConvex.val_eq_some_get (y.comp j) (right_ne_zero_of_mul hy_wne)]
            simp only [y, hji, ↓reduceDIte]
            rw [PointedConvex.ofOption_val_of_ne_zero _ _ _
              (mul_ne_zero (inv_ne_zero h1mt.ne') hxj)]
      have heq := (isVertex_iff x).1 hx _ _ t ht0 ht1 hx_comb
      have hw := congrArg (fun z : ConvexJoin A ↦ (z.comp i₀).weight) heq
      rw [ConvexJoin.comp_kappa_self, PointedConvex.ofOne_weight] at hw
      have hy0 : (y.comp i₀).weight = 0 := by simp [y]
      linarith
  · rintro ⟨i, a, ha, rfl⟩
    exact (isVertex_convexJoin_kappa_iff i a).2 ha

end Vertices

/-! ### 4. Distributions on a Disjoint Union (Proposition 3.4) -/

section SigmaStdSimplex

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

private noncomputable def sigmaStdSimplexForward (X : ι → Type v) :
    ConvexSpace.AffineMap ℝ (StdSimplex ℝ (Σ i : ι, X i))
      (ConvexJoin fun i ↦ StdSimplex ℝ (X i)) :=
  StdSimplex.affineMapMk fun z ↦
    ConvexJoin.kappa (fun i ↦ StdSimplex ℝ (X i)) z.1 (StdSimplex.single z.2)

private noncomputable def sigmaStdSimplexBackward (X : ι → Type v) :
    ConvexSpace.AffineMap ℝ (ConvexJoin fun i ↦ StdSimplex ℝ (X i))
      (StdSimplex ℝ (Σ i : ι, X i)) :=
  ConvexJoin.desc fun i ↦ StdSimplex.affineMap (Sigma.mk i)

/-- Canonical convex equivalence $\eta \colon D\left(\bigsqcup_{i \in \iota} X_i\right)
\xrightarrow{\sim} \bigstar_{i \in \iota} D(X_i)$, inverse to the coproduct map induced by the
inclusions $D(X_i) \hookrightarrow D\left(\bigsqcup_j X_j\right)$. -/
noncomputable def sigmaStdSimplexEquiv (X : ι → Type v) :
    ConvexEquiv (StdSimplex ℝ (Σ i : ι, X i)) (ConvexJoin fun i ↦ StdSimplex ℝ (X i)) where
  toFun := sigmaStdSimplexForward X
  invFun := sigmaStdSimplexBackward X
  left_inv P := by
    have hcomp : (sigmaStdSimplexBackward X).comp (sigmaStdSimplexForward X) =
        ConvexSpace.AffineMap.id (R := ℝ) (StdSimplex ℝ (Σ i : ι, X i)) := by
      apply StdSimplex.affineMap_ext
      intro ⟨i, x⟩
      simp [sigmaStdSimplexForward, sigmaStdSimplexBackward]
    exact DFunLike.congr_fun hcomp P
  right_inv z := by
    have hcomp : (sigmaStdSimplexForward X).comp (sigmaStdSimplexBackward X) =
        ConvexSpace.AffineMap.id (R := ℝ) (ConvexJoin fun i ↦ StdSimplex ℝ (X i)) := by
      rw [ConvexJoin.desc_unique]
      intro i
      apply StdSimplex.affineMap_ext
      intro x
      simp [sigmaStdSimplexForward, sigmaStdSimplexBackward]
    exact DFunLike.congr_fun hcomp z
  isAffineMap_toFun := (sigmaStdSimplexForward X).isAffineMap

theorem sigmaStdSimplexEquiv_toAffineMap (X : ι → Type v) :
    (sigmaStdSimplexEquiv X).toAffineMap =
      StdSimplex.affineMapMk fun z ↦
        ConvexJoin.kappa (fun i ↦ StdSimplex ℝ (X i)) z.1 (StdSimplex.single z.2) := by
  apply ConvexSpace.AffineMap.ext
  funext P
  rw [ConvexEquiv.toAffineMap_apply]
  rfl

theorem sigmaStdSimplexEquiv_symm_toAffineMap (X : ι → Type v) :
    (sigmaStdSimplexEquiv X).symm.toAffineMap =
      ConvexJoin.desc fun i ↦ StdSimplex.affineMap (Sigma.mk i) := by
  apply ConvexSpace.AffineMap.ext
  funext z
  rw [ConvexEquiv.toAffineMap_apply]
  apply (sigmaStdSimplexEquiv X).toEquiv.injective
  change (sigmaStdSimplexEquiv X) ((sigmaStdSimplexEquiv X).symm z) =
    (sigmaStdSimplexEquiv X) (sigmaStdSimplexBackward X z)
  rw [ConvexEquiv.apply_symm_apply']
  exact ((sigmaStdSimplexEquiv X).right_inv z).symm

@[simp, grind =]
theorem sigmaStdSimplexEquiv_single (X : ι → Type v) (i : ι) (x : X i) :
    sigmaStdSimplexEquiv X (StdSimplex.single ⟨i, x⟩) =
      ConvexJoin.kappa (fun j ↦ StdSimplex ℝ (X j)) i (StdSimplex.single x) := by
  rw [← ConvexEquiv.toAffineMap_apply, sigmaStdSimplexEquiv_toAffineMap]
  exact StdSimplex.affineMapMk_single
    (fun z : Σ j : ι, X j ↦
      ConvexJoin.kappa (fun j ↦ StdSimplex ℝ (X j)) z.1 (StdSimplex.single z.2))
    ⟨i, x⟩

@[simp, grind =]
theorem sigmaStdSimplexEquiv_symm_kappa (X : ι → Type v) (i : ι) (Q : StdSimplex ℝ (X i)) :
    (sigmaStdSimplexEquiv X).symm (ConvexJoin.kappa (fun j ↦ StdSimplex ℝ (X j)) i Q) =
      Q.map (Sigma.mk i) := by
  rw [← ConvexEquiv.toAffineMap_apply, sigmaStdSimplexEquiv_symm_toAffineMap,
    ConvexJoin.desc_kappa_apply, StdSimplex.coe_affineMap]

/-- Weight formula for $\eta(P)$: the $i$-th component weight is $\sum_{x \in X_i} P(x)$. -/
theorem sigmaStdSimplexEquiv_comp_weight (X : ι → Type v)
    (P : StdSimplex ℝ (Σ i : ι, X i)) (i : ι) :
    ((sigmaStdSimplexEquiv X P).comp i).weight =
      P.weights.sum (fun z r ↦ if z.1 = i then r else 0) := by
  rw [← ConvexEquiv.toAffineMap_apply, sigmaStdSimplexEquiv_toAffineMap,
    StdSimplex.affineMapMk_apply, ConvexJoin.comp_iConvexComb, PointedConvex.weight_iConvexComb]
  refine Finsupp.sum_congr fun ⟨j, x⟩ _ ↦ ?_
  by_cases hji : j = i
  · subst hji; simp
  · rw [ConvexJoin.comp_kappa_ne (Ne.symm hji), PointedConvex.zero_weight, mul_zero,
      ite_eq_right_iff.mpr (fun h ↦ (hji h).elim)]

/-- Finite-sum form of the $i$-th component weight when $X_i$ is finite. -/
theorem sigmaStdSimplexEquiv_comp_weight_fintype (X : ι → Type v) (i : ι) [Fintype (X i)]
    (P : StdSimplex ℝ (Σ j : ι, X j)) :
    ((sigmaStdSimplexEquiv X P).comp i).weight = ∑ y : X i, P.weights ⟨i, y⟩ := by
  rw [sigmaStdSimplexEquiv_comp_weight, Finsupp.sum, ← Finset.sum_filter]
  have hsub : (P.weights.support.filter fun z : Σ j : ι, X j ↦ z.1 = i) ⊆
      Finset.univ.map ⟨Sigma.mk i, sigma_mk_injective⟩ := by
    intro ⟨j, x⟩ hz
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
      true_and] at hz ⊢
    obtain ⟨_, rfl⟩ := hz
    exact ⟨x, rfl⟩
  rw [Finset.sum_subset hsub (fun z hzmap hz ↦ by
    rcases Finset.mem_map.1 hzmap with ⟨y, _, rfl⟩
    simp only [Finset.mem_filter, Finsupp.mem_support_iff, not_and] at hz
    by_contra hne
    exact hz hne rfl)]
  rw [Finset.sum_map]
  rfl

/-- Explicit conditional distribution formula: whenever the $i$-th component
weight $\lambda_i = \sum_{x \in X_i} P(x)$ is nonzero, the normalized distribution
$P^{(i)} \in D(X_i)$ satisfies $P^{(i)}(y) = P(i, y) / \lambda_i$. -/
theorem sigmaStdSimplexEquiv_comp_get_weights (X : ι → Type v)
    (P : StdSimplex ℝ (Σ i : ι, X i)) (i : ι)
    (h : ((sigmaStdSimplexEquiv X P).comp i).weight ≠ 0) (y : X i) :
    (((sigmaStdSimplexEquiv X P).comp i).get h).weights y =
      P.weights ⟨i, y⟩ / ((sigmaStdSimplexEquiv X P).comp i).weight := by
  classical
  let g : (Σ j : ι, X j) → PointedConvex (StdSimplex ℝ (X i)) := fun z ↦
    (ConvexJoin.kappa (fun j ↦ StdSimplex ℝ (X j)) z.1 (StdSimplex.single z.2)).comp i
  have hcomp : (sigmaStdSimplexEquiv X P).comp i = PointedConvex.sConvexComb (P.map g) := by
    rw [← ConvexEquiv.toAffineMap_apply, sigmaStdSimplexEquiv_toAffineMap,
      StdSimplex.affineMapMk_apply, ConvexJoin.comp_iConvexComb]
    rfl
  have hcw : PointedConvex.combWeight (P.map g) = ((sigmaStdSimplexEquiv X P).comp i).weight := by
    rw [hcomp]; rfl
  have hcw_ne : PointedConvex.combWeight (P.map g) ≠ 0 := hcw.symm ▸ h
  have hget : ((sigmaStdSimplexEquiv X P).comp i).get h =
      ConvexSpace.sConvexComb (PointedConvex.normalizedSimplex (P.map g) hcw_ne) := by
    apply Option.some.inj
    rw [← PointedConvex.val_eq_some_get _ h, hcomp]
    exact PointedConvex.ofOption_val_of_ne_zero _ _ _ hcw_ne
  rw [hget, StdSimplex.weights_sConvexComb, PointedConvex.weights_normalizedSimplex, hcw,
    Finsupp.sum_smul_index' (fun d ↦ zero_smul ℝ d.weights), PointedConvex.combFinsupp_map,
    Finsupp.sum_sum_index (fun d ↦ by simp) (fun d s₁ s₂ ↦ by rw [smul_eq_mul, smul_eq_mul,
      smul_eq_mul, mul_add, add_smul]),
    Finsupp.sum_apply, div_eq_inv_mul]
  have hpull : (P.weights.sum fun z r ↦
      ((r • PointedConvex.weightedFinsupp (g z)).sum fun d s ↦
        (((sigmaStdSimplexEquiv X P).comp i).weight⁻¹ • s) • d.weights) y) =
      ((sigmaStdSimplexEquiv X P).comp i).weight⁻¹ *
        P.weights.sum (fun z r ↦
          ((r • PointedConvex.weightedFinsupp (g z)).sum fun d s ↦ s • d.weights) y) := by
    simp only [Finsupp.sum, Finset.mul_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [hpull]
  congr 1
  rw [Finsupp.sum_eq_single ⟨i, y⟩]
  · simp only [g, ConvexJoin.comp_kappa_self, PointedConvex.weightedFinsupp_ofOne,
      Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [Finsupp.sum_single_index (zero_smul ℝ (StdSimplex.single y).weights)]
    simp
  · rintro ⟨j, x⟩ _ hne
    by_cases hji : j = i
    · subst hji
      have hxy : y ≠ x := fun hxy ↦ hne (by subst hxy; rfl)
      simp only [g, ConvexJoin.comp_kappa_self, PointedConvex.weightedFinsupp_ofOne,
        Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [Finsupp.sum_single_index (zero_smul ℝ (StdSimplex.single x).weights)]
      simp [Finsupp.single_eq_of_ne hxy]
    · simp [g, ConvexJoin.comp_kappa_ne (Ne.symm hji), PointedConvex.weightedFinsupp_zero]
  · intro _; simp

/-- Existential form of the conditional distribution formula. -/
theorem sigmaStdSimplexEquiv_comp_val_eq_some (X : ι → Type v)
    (P : StdSimplex ℝ (Σ i : ι, X i)) (i : ι)
    (h : ((sigmaStdSimplexEquiv X P).comp i).weight ≠ 0) :
    ∃ Q : StdSimplex ℝ (X i),
      ((sigmaStdSimplexEquiv X P).comp i).val = some Q ∧
        ∀ y : X i, Q.weights y = P.weights ⟨i, y⟩ / ((sigmaStdSimplexEquiv X P).comp i).weight :=
  ⟨((sigmaStdSimplexEquiv X P).comp i).get h,
    PointedConvex.val_eq_some_get _ h,
    sigmaStdSimplexEquiv_comp_get_weights X P i h⟩

/-- Naturality of $\eta \colon D\left(\bigsqcup_i X_i\right) \xrightarrow{\sim}
\bigstar_i D(X_i)$ with respect to a family of maps $f_i \colon X_i \to Y_i$. -/
theorem sigmaStdSimplexEquiv_naturality {X : ι → Type v} {Y : ι → Type w}
    (f : ∀ i : ι, X i → Y i) :
    (ConvexJoin.map fun i ↦ StdSimplex.affineMap (f i)).comp
        (sigmaStdSimplexEquiv X).toAffineMap =
      (sigmaStdSimplexEquiv Y).toAffineMap.comp (StdSimplex.affineMap (Sigma.map id f)) := by
  apply StdSimplex.affineMap_ext
  intro ⟨i, x⟩
  simp [Sigma.map]

/-- Pointwise naturality of `sigmaStdSimplexEquiv` with respect to $f_i \colon X_i \to Y_i$. -/
theorem sigmaStdSimplexEquiv_map {X : ι → Type v} {Y : ι → Type w}
    (f : ∀ i : ι, X i → Y i) (P : StdSimplex ℝ (Σ i : ι, X i)) :
    sigmaStdSimplexEquiv Y (P.map (Sigma.map id f)) =
      ConvexJoin.map (fun i ↦ StdSimplex.affineMap (f i)) (sigmaStdSimplexEquiv X P) := by
  simpa [ConvexEquiv.toAffineMap_apply] using
    (DFunLike.congr_fun (sigmaStdSimplexEquiv_naturality f) P).symm

end SigmaStdSimplex

end Papers.arxiv_2412_10963
