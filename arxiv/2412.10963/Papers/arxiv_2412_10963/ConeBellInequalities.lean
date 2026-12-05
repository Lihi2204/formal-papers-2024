module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aziz Kharoof, "The geometry of simplicial
   distributions on suspension scenarios", arXiv:2412.10963 (v1),
   https://arxiv.org/abs/2412.10963v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_10963/README.md. -/

public import Papers.arxiv_2412_10963.ConeContextuality
public import Papers.arxiv_2412_10963.ExamplesCHSH
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Convex.ConvexSpace.Defs

/-!
# Bell Inequalities on Cone Scenarios and Cone CHSH Inequalities

Formalizes Proposition 4.13 (`pro:BellineqCone`) and Example 4.14 (`ex:NewtypeBellineq`) from
Section 4.2 of `arXiv:2412.10963v1`:

1. **Lifted Bell inequalities on cone scenarios (`pro:BellineqCone`)**: for any Bell inequality
   $I$ ($\sum_r B_r p_{x_r}^{y_r} \le R$) on a connected scenario $(X, \Delta_{\mathbb{Z}_m})$
   and $j \in \mathbb{Z}_m$, the cone Bell inequality
   `coneBellInequality X m I j` evaluates to
   $\sum_r B_r p_{(c, x_r)}(j, y_r) - R \sum_{y} p_{(c, x_1)}(j, y) \le 0$. On any active
   component $p^{(j)}$ ($\lambda_j \ne 0$), this equals $\lambda_j (I.\mathrm{lhs}(p^{(j)}) - R)$,
   and on an inactive component ($\lambda_j = 0$) it evaluates trivially to $0 \le 0$. Consequently,
   lifting an `IsBellInequalitySystem` on $(X, \Delta_{\mathbb{Z}_m})$ yields an
   `IsBellInequalitySystem` on $(CX, \Delta_{\mathbb{Z}_m})$ (`isBellInequalitySystem_cone`).
2. **Cone CHSH Bell inequalities (`ex:NewtypeBellineq`)**: specializes `pro:BellineqCone` to the
   CHSH scenario $(X, \Delta_{\mathbb{Z}_2})$, formalizes the four generating $2$-simplices
   $\tau_1, \tau_2, \tau_3, \tau_4 \in (CX)_2$ and their face gluing relations, proves that the
   16 lifted inequalities `coneChshInequalities` form a complete `IsBellInequalitySystem`, and
   gives the explicit two-sided bounds $0 \le \dots \le 2 \sum_{a, b} p_{\tau_1}^{j a b}$ from
   Example 4.14.

## Main declarations

- `Papers.arxiv_2412_10963.coneBellTerm`,
  `Papers.arxiv_2412_10963.coneBellInequality`: lifted Bell term and Bell inequality on $CX$.
- `Papers.arxiv_2412_10963.coneBellInequality_lhs`,
  `Papers.arxiv_2412_10963.coneBellInequality_holds_iff`,
  `Papers.arxiv_2412_10963.isBellInequality_coneBellInequality`,
  `Papers.arxiv_2412_10963.isBellInequalitySystem_cone`: preservation of Bell inequalities and
  complete Bell inequality systems under the cone construction (`pro:BellineqCone`).
- `Papers.arxiv_2412_10963.coneChshτ`, `Papers.arxiv_2412_10963.coneChshτ_gluing_12`,
  `Papers.arxiv_2412_10963.coneChshInequalities`,
  `Papers.arxiv_2412_10963.coneChshInequalities_holds_iff`,
  `Papers.arxiv_2412_10963.isBellInequalitySystem_coneChsh`: cone CHSH $2$-simplices, gluing,
  and the 16 Bell inequalities of $(CX, \Delta_{\mathbb{Z}_2})$ (`ex:NewtypeBellineq`).

## Source correspondence

- Section 4.2 of
  `main.tex` (`arXiv:2412.10963v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_10963

open CategoryTheory Simplicial Opposite Convexity

/-! ### 1. Lifted Bell Inequalities on Cone Scenarios -/

private def coneOutcomeLift {m n : ℕ} (j : ZMod m) (y : (deltaZMod m) _⦋n⦌) :
    (deltaZMod m) _⦋n + 1⦌ :=
  Fin.cases (motive := fun _ ↦ ZMod m) j (y : Fin (n + 1) → ZMod m)

private lemma coneOutcomeLift_eq {m n : ℕ} (j : ZMod m) (y : (deltaZMod m) _⦋n⦌) :
    coneOutcomeLift j y = Fin.cases (motive := fun _ ↦ ZMod m) j y := by rfl

/-- Lift a single Bell term $B \cdot p_x(y)$ on $(X, \Delta_{\mathbb{Z}_m})$ to the cone term
$B \cdot p_{(c, x)}(j, y)$ on $(CX, \Delta_{\mathbb{Z}_m})$. -/
def coneBellTerm (m : ℕ) {X : SSet.{0}} (j : ZMod m) (t : BellTerm X (deltaZMod m)) :
    BellTerm (coneSSet X) (deltaZMod m) where
  dim := t.dim + 1
  coeff := t.coeff
  meas := conePairSimplex t.meas
  out := coneOutcomeLift j t.out

/-- Lift a Bell inequality $\sum_{r=1}^k B_r p_{x_r}^{y_r} \le R$ on $(X, \Delta_{\mathbb{Z}_m})$
to the $j$-th cone Bell inequality
$\sum_{r=1}^k B_r p_{(c, x_r)}(j, y_r) - R \sum_y p_{(c, x_1)}(j, y) \le 0$ on
$(CX, \Delta_{\mathbb{Z}_m})$ (`pro:BellineqCone`), using the first term $x_1$ for the total
component weight. -/
noncomputable def coneBellInequality (X : SSet.{0}) (m : ℕ) [NeZero m]
    (I : BellInequality X (deltaZMod m)) (j : ZMod m) :
    BellInequality (coneSSet X) (deltaZMod m) :=
  match I.terms with
  | [] => ⟨[], I.bound⟩
  | t₀ :: _ =>
    let lhsTerms := I.terms.map (coneBellTerm m j)
    let rhsTerms :=
      (Finset.univ : Finset ((deltaZMod m) _⦋t₀.dim⦌)).toList.map fun y ↦
        ⟨t₀.dim + 1, -I.bound, conePairSimplex t₀.meas, coneOutcomeLift j y⟩
    ⟨lhsTerms ++ rhsTerms, 0⟩

private lemma list_sum_map_toList {α : Type*} (s : Finset α) (f : α → ℝ) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  change (Multiset.ofList (s.toList.map f)).sum = (s.1.map f).sum
  rw [← Multiset.map_coe, Finset.coe_toList]

private lemma sum_coneBellTerms_none {X : SSet.{0}} (hX : IsConnectedSSet X)
    (m : ℕ) [NeZero m] (j : ZMod m) (p : sDist (coneSSet X) (deltaZMod m))
    (hnone : ((coneSDistEquiv X hX m p).comp j).val = none)
    (L : List (BellTerm X (deltaZMod m))) :
    ((L.map (coneBellTerm m j)).map fun s ↦ s.coeff * p.prob s.meas s.out).sum = 0 := by
  induction L with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, ih, add_zero]
    have hprob := coneSDistEquiv_prob_conePairSimplex_cases X hX m p j t.meas t.out
    rw [hnone] at hprob
    change t.coeff * p.prob (conePairSimplex t.meas) (coneOutcomeLift j t.out) = 0
    rw [coneOutcomeLift_eq, hprob, mul_zero]

private lemma sum_coneBellTerms_some {X : SSet.{0}} (hX : IsConnectedSSet X)
    (m : ℕ) [NeZero m] (j : ZMod m) (p : sDist (coneSSet X) (deltaZMod m))
    (q : sDist X (deltaZMod m)) (hsome : ((coneSDistEquiv X hX m p).comp j).val = some q)
    (L : List (BellTerm X (deltaZMod m))) :
    ((L.map (coneBellTerm m j)).map fun s ↦ s.coeff * p.prob s.meas s.out).sum =
      ((coneSDistEquiv X hX m p).comp j).weight *
        (L.map fun t ↦ t.coeff * q.prob t.meas t.out).sum := by
  induction L with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have hprob := coneSDistEquiv_prob_conePairSimplex_cases X hX m p j t.meas t.out
    rw [hsome] at hprob
    dsimp only at hprob
    change t.coeff * p.prob (conePairSimplex t.meas) (coneOutcomeLift j t.out) + _ = _
    rw [coneOutcomeLift_eq, hprob]
    ring

/-- Explicit LHS formula for the cone-lifted Bell inequality:
on an inactive component ($\lambda_j = 0$) the LHS is $0$, and on an active component
$p^{(j)}$ ($\lambda_j \ne 0$) it equals $\lambda_j (I.\mathrm{lhs}(p^{(j)}) - I.\mathrm{bound})$. -/
theorem coneBellInequality_lhs {X : SSet.{0}} (hX : IsConnectedSSet X) (m : ℕ) [NeZero m]
    {I : BellInequality X (deltaZMod m)} (hI : I.terms ≠ []) (j : ZMod m)
    (p : sDist (coneSSet X) (deltaZMod m)) :
    (coneBellInequality X m I j).lhs p =
      match ((coneSDistEquiv X hX m p).comp j).val with
      | none => 0
      | some q => ((coneSDistEquiv X hX m p).comp j).weight * (I.lhs q - I.bound) := by
  obtain ⟨t₀, ts, hterms⟩ := List.exists_cons_of_ne_nil hI
  rw [BellInequality.lhs_def, coneBellInequality]
  have hmatch : (match I.terms with
      | [] => ⟨[], I.bound⟩
      | t₀ :: _ =>
        let lhsTerms := I.terms.map (coneBellTerm m j)
        let rhsTerms :=
          (Finset.univ : Finset ((deltaZMod m) _⦋t₀.dim⦌)).toList.map fun y ↦
            ⟨t₀.dim + 1, -I.bound, conePairSimplex t₀.meas, coneOutcomeLift j y⟩
        ⟨lhsTerms ++ rhsTerms, 0⟩ : BellInequality (coneSSet X) (deltaZMod m)) =
      ⟨I.terms.map (coneBellTerm m j) ++
        ((Finset.univ : Finset ((deltaZMod m) _⦋t₀.dim⦌)).toList.map fun y ↦
          ⟨t₀.dim + 1, -I.bound, conePairSimplex t₀.meas, coneOutcomeLift j y⟩), 0⟩ := by
    rw [hterms]
  rw [hmatch]
  dsimp only
  rw [List.map_append, List.sum_append]
  have hrhs_sum :
      (((Finset.univ : Finset ((deltaZMod m) _⦋t₀.dim⦌)).toList.map fun y ↦
            ⟨t₀.dim + 1, -I.bound, conePairSimplex t₀.meas, coneOutcomeLift j y⟩).map
          fun s : BellTerm (coneSSet X) (deltaZMod m) ↦ s.coeff * p.prob s.meas s.out).sum =
        (-I.bound) * ((coneSDistEquiv X hX m p).comp j).weight := by
    rw [List.map_map, list_sum_map_toList]
    dsimp only [Function.comp_def]
    simp_rw [coneOutcomeLift_eq]
    rw [← Finset.mul_sum, coneSDistEquiv_comp_weight X hX m p j t₀.meas]
  rw [hrhs_sum]
  cases hval : ((coneSDistEquiv X hX m p).comp j).val with
  | none =>
    have hw0 : ((coneSDistEquiv X hX m p).comp j).weight = 0 :=
      ((coneSDistEquiv X hX m p).comp j).weight_eq_zero_iff.2 hval
    rw [sum_coneBellTerms_none hX m j p hval I.terms, hw0, mul_zero, add_zero]
  | some q =>
    rw [sum_coneBellTerms_some hX m j p q hval I.terms, ← BellInequality.lhs_def]
    ring

theorem coneBellInequality_bound {X : SSet.{0}} (m : ℕ) [NeZero m]
    {I : BellInequality X (deltaZMod m)} (hI : I.terms ≠ []) (j : ZMod m) :
    (coneBellInequality X m I j).bound = 0 := by
  obtain ⟨t₀, ts, hterms⟩ := List.exists_cons_of_ne_nil hI
  rw [coneBellInequality]
  split
  · rename_i hnil; exact absurd hnil hI
  · rfl

/-- Satisfaction equivalence for `coneBellInequality`: $p$ satisfies `coneBellInequality X m I j`
if and only if its active $j$-th component $p^{(j)}$ (when $\lambda_j \ne 0$) satisfies $I$. -/
theorem coneBellInequality_holds_iff {X : SSet.{0}} (hX : IsConnectedSSet X) (m : ℕ) [NeZero m]
    {I : BellInequality X (deltaZMod m)} (hI : I.terms ≠ []) (j : ZMod m)
    (p : sDist (coneSSet X) (deltaZMod m)) :
    (coneBellInequality X m I j).Holds p ↔
      ∀ q : sDist X (deltaZMod m),
        ((coneSDistEquiv X hX m p).comp j).val = some q → I.Holds q := by
  rw [BellInequality.holds_iff, coneBellInequality_lhs hX m hI j p,
    coneBellInequality_bound m hI j]
  simp_rw [BellInequality.holds_iff]
  cases hval : ((coneSDistEquiv X hX m p).comp j).val with
  | none =>
    simp
  | some q =>
    have hw_ne : ((coneSDistEquiv X hX m p).comp j).weight ≠ 0 :=
      ((coneSDistEquiv X hX m p).comp j).weight_ne_zero_iff.2 (by rw [hval]; rfl)
    have hw_pos : 0 < ((coneSDistEquiv X hX m p).comp j).weight :=
      lt_of_le_of_ne ((coneSDistEquiv X hX m p).comp j).weight_nonneg (Ne.symm hw_ne)
    constructor
    · intro hle q' hq'
      cases Option.some.inj hq'
      have hsub : I.lhs q - I.bound ≤ 0 := nonpos_of_mul_nonpos_right hle hw_pos
      linarith
    · intro hle
      exact mul_nonpos_of_nonneg_of_nonpos hw_pos.le (sub_nonpos.2 (hle q rfl))

@[simp]
theorem coneBellInequality_lhs_coneBeta {X : SSet.{0}} (hX : IsConnectedSSet X)
    (m : ℕ) [NeZero m] {I : BellInequality X (deltaZMod m)} (hI : I.terms ≠ [])
    (j : ZMod m) (q : sDist X (deltaZMod m)) :
    (coneBellInequality X m I j).lhs (coneBeta X hX m j q) = I.lhs q - I.bound := by
  rw [coneBellInequality_lhs hX m hI j (coneBeta X hX m j q), ← coneSDistEquiv_symm_kappa,
    ConvexEquiv.apply_symm_apply', ConvexJoin.comp_kappa_self, PointedConvex.ofOne_weight,
    PointedConvex.ofOne_val]
  dsimp only
  rw [one_mul]

/-- Every Bell inequality on $(X, \Delta_{\mathbb{Z}_m})$ lifts to $m$ Bell inequalities on the
cone scenario $(CX, \Delta_{\mathbb{Z}_m})$. -/
theorem isBellInequality_coneBellInequality {X : SSet.{0}} (hX : IsConnectedSSet X)
    (m : ℕ) [NeZero m] {I : BellInequality X (deltaZMod m)} (hI : IsBellInequality I)
    (j : ZMod m) :
    IsBellInequality (coneBellInequality X m I j) := by
  have hne := hI.terms_ne_nil
  rw [isBellInequality_def] at hI
  rcases hI with ⟨hhold, ⟨q₀, hq₀_nc, hq₀_sat⟩, ⟨q₁, hq₁_ctx, hq₁_viol⟩⟩
  rw [isBellInequality_def]
  refine ⟨fun p hp ↦ ?_, ?_, ?_⟩
  · exact (coneBellInequality_holds_iff hX m hne j p).2 fun q hval ↦
      hhold q ((isNoncontextual_cone_iff_active hX m p).1 hp j q hval)
  · refine ⟨coneBeta X hX m j q₀, (isNoncontextual_coneBeta_iff X hX m j q₀).2 hq₀_nc, ?_⟩
    rw [BellInequality.saturated_iff, coneBellInequality_lhs_coneBeta hX m hne j q₀,
      coneBellInequality_bound m hne j, (BellInequality.saturated_iff _ _).1 hq₀_sat, sub_self]
  · refine ⟨coneBeta X hX m j q₁, ?_, ?_⟩
    · rw [isContextual_iff, isNoncontextual_coneBeta_iff]
      rw [isContextual_iff] at hq₁_ctx
      exact hq₁_ctx
    · rw [BellInequality.holds_iff, coneBellInequality_lhs_coneBeta hX m hne j q₁,
        coneBellInequality_bound m hne j]
      rw [BellInequality.holds_iff] at hq₁_viol
      linarith

/-- Proposition: if $\{I_r\}_{r \in \iota}$ is a complete Bell
inequality system for $(X, \Delta_{\mathbb{Z}_m})$ with $X$ connected, then the $m$-fold family
$\{\text{coneBellInequality}\ X\ m\ (I_r)\ j\}_{(r, j) \in \iota \times \mathbb{Z}_m}$ is a
complete Bell inequality system for $(CX, \Delta_{\mathbb{Z}_m})$. -/
theorem isBellInequalitySystem_cone {X : SSet.{0}} (hX : IsConnectedSSet X) (m : ℕ) [NeZero m]
    {ι : Type*} (I : ι → BellInequality X (deltaZMod m)) (hSys : IsBellInequalitySystem I) :
    IsBellInequalitySystem (fun p : ι × ZMod m ↦ coneBellInequality X m (I p.1) p.2) := by
  rw [isBellInequalitySystem_iff] at hSys ⊢
  refine ⟨fun r ↦ isBellInequality_coneBellInequality hX m (hSys.1 r.1) r.2, fun p ↦ ?_⟩
  rw [isNoncontextual_cone_iff_active hX m p]
  have hne : ∀ r₁ : ι, (I r₁).terms ≠ [] := fun r₁ ↦ (hSys.1 r₁).terms_ne_nil
  constructor
  · intro hp ⟨r₁, j⟩
    exact (coneBellInequality_holds_iff hX m (hne r₁) j p).2 fun q hval ↦
      (hSys.2 q).1 (hp j q hval) r₁
  · intro hp j q hval
    exact (hSys.2 q).2 fun r₁ ↦
      (coneBellInequality_holds_iff hX m (hne r₁) j p).1 (hp (r₁, j)) q hval

/-! ### 2. Cone CHSH Scenario and the 16 Cone Bell Inequalities -/

/-- A $2$-simplex of $\Delta_{\mathbb{Z}_m}$ determined by a triple $(a, b, c) \in \mathbb{Z}_m^3$.
-/
@[expose]
def deltaZMod2 {m : ℕ} (a b c : ZMod m) : (deltaZMod m) _⦋2⦌ :=
  ![a, b, c]

@[simp, grind =]
theorem deltaZMod2_zero {m : ℕ} (a b c : ZMod m) : deltaZMod2 a b c 0 = a := by rfl

@[simp, grind =]
theorem deltaZMod2_one {m : ℕ} (a b c : ZMod m) : deltaZMod2 a b c 1 = b := by rfl

@[simp, grind =]
theorem deltaZMod2_two {m : ℕ} (a b c : ZMod m) : deltaZMod2 a b c 2 = c := by rfl

theorem fin_cases_deltaZMod1_eq_deltaZMod2 {m : ℕ} (a b c : ZMod m) :
    Fin.cases (motive := fun _ ↦ ZMod m) a (deltaZMod1 b c) = deltaZMod2 a b c := by
  funext t
  fin_cases t <;> rfl

/-- The four generating $2$-simplices $\tau_e = (c, \sigma_e) \in (CX)_2$ ($e \in \mathbb{Z}_4$)
of the cone over the CHSH measurement space (`ex:NewtypeBellineq`). -/
@[expose]
def coneChshτ (e : ZMod 4) : (coneSSet chshSSet) _⦋2⦌ :=
  conePairSimplex (chshEdge e)

/-- First generating $2$-simplex $\tau_1 = (c, \sigma_1)$ of $C(\mathrm{CHSH})$. -/
def coneChshτ₁ : (coneSSet chshSSet) _⦋2⦌ := coneChshτ 0

/-- Second generating $2$-simplex $\tau_2 = (c, \sigma_2)$ of $C(\mathrm{CHSH})$. -/
def coneChshτ₂ : (coneSSet chshSSet) _⦋2⦌ := coneChshτ 1

/-- Third generating $2$-simplex $\tau_3 = (c, \sigma_3)$ of $C(\mathrm{CHSH})$. -/
def coneChshτ₃ : (coneSSet chshSSet) _⦋2⦌ := coneChshτ 2

/-- Fourth generating $2$-simplex $\tau_4 = (c, \sigma_4)$ of $C(\mathrm{CHSH})$. -/
def coneChshτ₄ : (coneSSet chshSSet) _⦋2⦌ := coneChshτ 3

/-- Cyclic $2$-simplex gluing relation $d_1(\tau_e) = d_2(\tau_{e+1})$ in $C(\mathrm{CHSH})$. -/
theorem coneChshτ_gluing (e : ZMod 4) :
    (coneSSet chshSSet).δ 1 (coneChshτ e) = (coneSSet chshSSet).δ 2 (coneChshτ (e + 1)) := by
  change (coneSSet chshSSet).δ (0 : Fin 2).succ (conePairSimplex (chshEdge e)) =
    (coneSSet chshSSet).δ (1 : Fin 2).succ (conePairSimplex (chshEdge (e + 1)))
  rw [conePairSimplex_δ_succ, conePairSimplex_δ_succ, chshEdge_δ_zero, chshEdge_δ_one]

/-- Gluing relation $d_1(\tau_1) = d_2(\tau_2)$ (`ex:NewtypeBellineq`). -/
theorem coneChshτ_gluing_12 :
    (coneSSet chshSSet).δ 1 coneChshτ₁ = (coneSSet chshSSet).δ 2 coneChshτ₂ :=
  coneChshτ_gluing 0

/-- Gluing relation $d_1(\tau_2) = d_2(\tau_3)$ (`ex:NewtypeBellineq`). -/
theorem coneChshτ_gluing_23 :
    (coneSSet chshSSet).δ 1 coneChshτ₂ = (coneSSet chshSSet).δ 2 coneChshτ₃ :=
  coneChshτ_gluing 1

/-- Gluing relation $d_1(\tau_3) = d_2(\tau_4)$ (`ex:NewtypeBellineq`). -/
theorem coneChshτ_gluing_34 :
    (coneSSet chshSSet).δ 1 coneChshτ₃ = (coneSSet chshSSet).δ 2 coneChshτ₄ :=
  coneChshτ_gluing 2

/-- Gluing relation $d_1(\tau_4) = d_2(\tau_1)$ (`ex:NewtypeBellineq`). -/
theorem coneChshτ_gluing_41 :
    (coneSSet chshSSet).δ 1 coneChshτ₄ = (coneSSet chshSSet).δ 2 coneChshτ₁ :=
  coneChshτ_gluing 3

/-- The 16 Bell inequalities of the cone CHSH scenario $(CX, \Delta_{\mathbb{Z}_2})$ obtained by
applying Proposition `pro:BellineqCone` to the 8 CHSH inequalities (`ex:NewtypeBellineq`). -/
noncomputable def coneChshInequalities (r : Fin 8) (j : ZMod 2) :
    BellInequality (coneSSet chshSSet) (deltaZMod 2) :=
  coneBellInequality chshSSet 2 (chshInequalities r) j

/-- Cone-edge correlation $p_{\tau_e}^{j00} + p_{\tau_e}^{j11}$ for $j \in \mathbb{Z}_2$ and
$e \in \mathbb{Z}_4$. -/
@[expose]
def coneChshCorr (p : sDist (coneSSet chshSSet) (deltaZMod 2)) (j : ZMod 2) (e : ZMod 4) : ℝ :=
  p.prob (coneChshτ e) (deltaZMod2 j 0 0) + p.prob (coneChshτ e) (deltaZMod2 j 1 1)

/-- Signed four-edge CHSH expression at cone outcome $j \in \mathbb{Z}_2$ (`ex:NewtypeBellineq`).
-/
@[expose]
def coneChshExpr (j : ZMod 2) (k : ZMod 4)
    (p : sDist (coneSSet chshSSet) (deltaZMod 2)) : ℝ :=
  (if (0 : ZMod 4) = k then -1 else 1) * coneChshCorr p j 0 +
    (if (1 : ZMod 4) = k then -1 else 1) * coneChshCorr p j 1 +
    (if (2 : ZMod 4) = k then -1 else 1) * coneChshCorr p j 2 +
    (if (3 : ZMod 4) = k then -1 else 1) * coneChshCorr p j 3

/-- Marginal cone weight $\lambda_j = p_{\tau_1}^{j00} + p_{\tau_1}^{j01} + p_{\tau_1}^{j10} +
p_{\tau_1}^{j11}$ appearing on the right-hand side of `ex:NewtypeBellineq`. -/
@[expose]
def coneChshWeightSum (j : ZMod 2) (p : sDist (coneSSet chshSSet) (deltaZMod 2)) : ℝ :=
  p.prob coneChshτ₁ (deltaZMod2 j 0 0) + p.prob coneChshτ₁ (deltaZMod2 j 0 1) +
    p.prob coneChshτ₁ (deltaZMod2 j 1 0) + p.prob coneChshτ₁ (deltaZMod2 j 1 1)

private lemma zmod2_eq_zero_or_one' (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma deltaZMod1_eq_iff' {a b c d : ZMod 2} :
    deltaZMod1 a b = deltaZMod1 c d ↔ a = c ∧ b = d :=
  ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩,
   fun ⟨h1, h2⟩ ↦ funext fun i ↦ by fin_cases i <;> simp [h1, h2]⟩

private lemma deltaZMod1_eta' (y : (deltaZMod 2) _⦋1⦌) : y = deltaZMod1 (y 0) (y 1) :=
  funext fun i ↦ by fin_cases i <;> rfl

private lemma sum_deltaZMod1_zmod2 (g : (deltaZMod 2) _⦋1⦌ → ℝ) :
    ∑ y : (deltaZMod 2) _⦋1⦌, g y =
      g (deltaZMod1 0 0) + g (deltaZMod1 0 1) + g (deltaZMod1 1 0) + g (deltaZMod1 1 1) := by
  have huniv : (Finset.univ : Finset ((deltaZMod 2) _⦋1⦌)) =
      {deltaZMod1 0 0, deltaZMod1 0 1, deltaZMod1 1 0, deltaZMod1 1 1} := by
    ext y; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rw [deltaZMod1_eta' y]
    rcases zmod2_eq_zero_or_one' (y 0) with h0 | h0 <;>
      rcases zmod2_eq_zero_or_one' (y 1) with h1 | h1 <;> simp [h0, h1]
  rw [huniv, Finset.sum_insert (by simp [deltaZMod1_eq_iff']),
    Finset.sum_insert (by simp [deltaZMod1_eq_iff']),
    Finset.sum_pair (by simp [deltaZMod1_eq_iff'])]
  ring

private lemma coneChshWeightSum_eq (j : ZMod 2)
    (p : sDist (coneSSet chshSSet) (deltaZMod 2)) :
    coneChshWeightSum j p =
      ((coneSDistEquiv chshSSet isConnectedSSet_chshSSet 2 p).comp j).weight := by
  rw [coneSDistEquiv_comp_weight chshSSet isConnectedSSet_chshSSet 2 p j (chshEdge 0),
    sum_deltaZMod1_zmod2]
  simp only [coneChshWeightSum, coneChshτ₁, coneChshτ,
    fin_cases_deltaZMod1_eq_deltaZMod2]

private lemma coneChshCorr_eq_cases (p : sDist (coneSSet chshSSet) (deltaZMod 2))
    (j : ZMod 2) (e : ZMod 4) :
    coneChshCorr p j e =
      match ((coneSDistEquiv chshSSet isConnectedSSet_chshSSet 2 p).comp j).val with
      | none => 0
      | some q =>
        ((coneSDistEquiv chshSSet isConnectedSSet_chshSSet 2 p).comp j).weight * chshCorr q e := by
  rw [coneChshCorr, coneChshτ, ← fin_cases_deltaZMod1_eq_deltaZMod2 j 0 0,
    ← fin_cases_deltaZMod1_eq_deltaZMod2 j 1 1,
    coneSDistEquiv_prob_conePairSimplex_cases, coneSDistEquiv_prob_conePairSimplex_cases]
  cases ((coneSDistEquiv chshSSet isConnectedSSet_chshSSet 2 p).comp j).val with
  | none => simp
  | some q =>
    dsimp only
    rw [chshCorr_def, mul_add]

private lemma coneChshExpr_eq_cases (j : ZMod 2) (k : ZMod 4)
    (p : sDist (coneSSet chshSSet) (deltaZMod 2)) :
    coneChshExpr j k p =
      match ((coneSDistEquiv chshSSet isConnectedSSet_chshSSet 2 p).comp j).val with
      | none => 0
      | some q =>
        ((coneSDistEquiv chshSSet isConnectedSSet_chshSSet 2 p).comp j).weight *
          chshExpr k q := by
  rw [coneChshExpr, coneChshCorr_eq_cases p j 0, coneChshCorr_eq_cases p j 1,
    coneChshCorr_eq_cases p j 2, coneChshCorr_eq_cases p j 3]
  cases ((coneSDistEquiv chshSSet isConnectedSSet_chshSSet 2 p).comp j).val with
  | none => simp
  | some q =>
    dsimp only
    rw [chshExpr_def]
    ring

/-- The 16 lifted CHSH inequalities form a complete Bell inequality system for the cone CHSH
scenario $(C(\mathrm{CHSH}), \Delta_{\mathbb{Z}_2})$. -/
theorem isBellInequalitySystem_coneChsh :
    IsBellInequalitySystem (fun p : Fin 8 × ZMod 2 ↦ coneChshInequalities p.1 p.2) :=
  isBellInequalitySystem_cone isConnectedSSet_chshSSet 2 chshInequalities
    isBellInequalitySystem_chsh

/-- Explicit two-sided form of all 16 cone CHSH Bell inequalities:
for `r < 4` the inequality is $\mathrm{coneChshExpr}(j, 3 - r, p) \le 2 \lambda_j$, and for
`4 ≤ r` it is $0 \le \mathrm{coneChshExpr}(j, 3 - r, p)$, where
$\lambda_j = p_{\tau_1}^{j00} + p_{\tau_1}^{j01} + p_{\tau_1}^{j10} + p_{\tau_1}^{j11}$. -/
theorem coneChshInequalities_holds_iff (r : Fin 8) (j : ZMod 2)
    (p : sDist (coneSSet chshSSet) (deltaZMod 2)) :
    (coneChshInequalities r j).Holds p ↔
      if r.val < 4 then
        coneChshExpr j (3 - (r.val : ZMod 4)) p ≤ 2 * coneChshWeightSum j p
      else 0 ≤ coneChshExpr j (3 - (r.val : ZMod 4)) p := by
  have hne := (isBellInequality_chshInequalities r).terms_ne_nil
  rw [coneChshInequalities, coneBellInequality_holds_iff isConnectedSSet_chshSSet 2 hne j p,
    coneChshExpr_eq_cases, coneChshWeightSum_eq]
  cases hval : ((coneSDistEquiv chshSSet isConnectedSSet_chshSSet 2 p).comp j).val with
  | none =>
    have hw0 : ((coneSDistEquiv chshSSet isConnectedSSet_chshSSet 2 p).comp j).weight = 0 :=
      ((coneSDistEquiv chshSSet isConnectedSSet_chshSSet 2 p).comp j).weight_eq_zero_iff.2 hval
    simp [hw0]
  | some q =>
    dsimp only
    have hw_ne : ((coneSDistEquiv chshSSet isConnectedSSet_chshSSet 2 p).comp j).weight ≠ 0 :=
      ((coneSDistEquiv chshSSet isConnectedSSet_chshSSet 2 p).comp j).weight_ne_zero_iff.2
        (by rw [hval]; rfl)
    have hw_pos :
        0 < ((coneSDistEquiv chshSSet isConnectedSSet_chshSSet 2 p).comp j).weight :=
      lt_of_le_of_ne
        ((coneSDistEquiv chshSSet isConnectedSSet_chshSSet 2 p).comp j).weight_nonneg
        (Ne.symm hw_ne)
    have hq_holds : (∀ q₁ : sDist chshSSet (deltaZMod 2),
          some q = some q₁ → (chshInequalities r).Holds q₁) ↔
        (chshInequalities r).lhs q ≤ (chshInequalities r).bound :=
      ⟨fun h ↦ (BellInequality.holds_iff _ _).1 (h q rfl),
       fun h _ hq ↦ (Option.some.inj hq) ▸ (BellInequality.holds_iff _ _).2 h⟩
    rw [hq_holds, chshInequalities_lhs, chshInequalities_bound]
    by_cases hlt : r.val < 4
    · simp only [hlt, ↓reduceIte, one_mul]
      rw [mul_comm 2]
      exact ⟨fun h ↦ mul_le_mul_of_nonneg_left h hw_pos.le,
        fun h ↦ le_of_mul_le_mul_left h hw_pos⟩
    · simp only [hlt, ↓reduceIte, neg_one_mul, neg_nonpos]
      exact ⟨fun h ↦ mul_nonneg hw_pos.le h, fun h ↦ nonneg_of_mul_nonneg_right h hw_pos⟩

end Papers.arxiv_2412_10963
