module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Berkholz, Moritz Lichter, Harry
   Vinall-Smeeth, "Supercritical Size-Width Tree-Like Resolution Trade-Offs for Graph
   Isomorphism", arXiv:2407.17947, https://arxiv.org/abs/2407.17947. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17947.WalkTwistings
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Torus Virtual Cordons and Structural Cordon Properties

This module formalizes the torus virtual cordon foundation for Section 6.1 and Appendix D of
Christoph Berkholz, Moritz Lichter, and Harry Vinall-Smeeth, *Supercritical Size-Width Tree-Like
Resolution Trade-Offs for Graph Isomorphism* (`arXiv:2407.17947`), including completely
unconditional proofs of the cited structural cordon results from
de Rezende–Fleming–Janett–Nordström–Pang (2024):

- Base equivalence classes `GridClass P`, row/residue projections `classRow`, `classMod`, and
  per-row class sets `rowClasses`.
- Torus `t`-virtual cordons (`IsTorusCordon`) and `t`-criticality (`IsTCritical`), together with
  **Torus Proposition 4.9** (`torusCordon_agree_on_single_rows`) and
  **Lemma `lem:separator-move-when-some-are-fixed`** (`separator_move_when_some_are_fixed`).

## Main definitions

- `Papers.arxiv_2407_17947.GridClass`, `Papers.arxiv_2407_17947.gridClass`
- `Papers.arxiv_2407_17947.classRow`, `Papers.arxiv_2407_17947.classMod`,
  `Papers.arxiv_2407_17947.rowClasses`
- `Papers.arxiv_2407_17947.IsTorusCordon`, `Papers.arxiv_2407_17947.IsTCritical`

## Main results

- `Papers.arxiv_2407_17947.torusCordon_agree_on_single_rows`
- `Papers.arxiv_2407_17947.separator_move_when_some_are_fixed`
  (Lemma `lem:separator-move-when-some-are-fixed`)
-/

public section

namespace Papers.arxiv_2407_17947

/-! ### Base classes, row projections, and arithmetic helpers -/

section GridClasses

/-- Base equivalence classes `V(cylGrid k P.totalLen) / gridComp P`. -/
abbrev GridClass {k t : ℕ} (P : GridCompParams k t) :=
  BaseClass (cylGrid k P.totalLen) P.isCompression_gridComp

/-- Computable `DecidableEq` instance on `GridClass P`, derived from `P.decidableRelGridComp`. -/
instance decidableEqGridClass {k t : ℕ} (P : GridCompParams k t) : DecidableEq (GridClass P) := by
  let : DecidableRel (baseSetoid P.isCompression_gridComp).r :=
    fun u v ↦ decidable_of_iff (P.gridComp u v) (baseSetoid_rel_iff P.isCompression_gridComp).symm
  exact Quotient.decidableEq

/-- Quotient map sending a grid vertex to its `gridComp P`-equivalence class. -/
def gridClass {k t : ℕ} (P : GridCompParams k t) (u : GridPos k P.totalLen) : GridClass P :=
  Quotient.mk (baseSetoid P.isCompression_gridComp) u

/-- Equality of `gridClass P` equals `P.gridComp`. -/
theorem gridClass_eq_iff {k t : ℕ} (P : GridCompParams k t) {u v : GridPos k P.totalLen} :
    gridClass P u = gridClass P v ↔ P.gridComp u v := by
  unfold gridClass
  exact baseClass_eq_iff P.isCompression_gridComp

/-- The row index of a `gridComp P`-equivalence class (invariant across equivalent vertices). -/
def classRow {k t : ℕ} (P : GridCompParams k t) : GridClass P → Fin k :=
  Quotient.lift (fun u ↦ u.row) fun u v h ↦ by
    have hrel : P.gridComp u v := (baseSetoid_rel_iff P.isCompression_gridComp).1 h
    rcases (P.gridComp_iff u v).1 hrel with rfl | ⟨hr, _⟩
    · rfl
    · exact hr

/-- Row projection of a `gridClass`. -/
@[simp] theorem classRow_mk {k t : ℕ} (P : GridCompParams k t) (u : GridPos k P.totalLen) :
    classRow P (gridClass P u) = u.row := by rfl

/-- The column residue of a `gridComp P`-equivalence class modulo its row period `P.rowPeriod`. -/
def classMod {k t : ℕ} (P : GridCompParams k t) : GridClass P → ℕ :=
  Quotient.lift (fun u ↦ u.col.val % P.rowPeriod u.row) fun u v h ↦ by
    have hrel : P.gridComp u v := (baseSetoid_rel_iff P.isCompression_gridComp).1 h
    rcases (P.gridComp_iff u v).1 hrel with rfl | ⟨hr, _, _, hm⟩
    · rfl
    · simpa [hr] using hm

/-- Residue projection of a `gridClass`. -/
@[simp] theorem classMod_mk {k t : ℕ} (P : GridCompParams k t) (u : GridPos k P.totalLen) :
    classMod P (gridClass P u) = u.col.val % P.rowPeriod u.row := by rfl

/-- `classMod P C < P.rowPeriod (classRow P C)`. -/
theorem classMod_lt {k t : ℕ} (P : GridCompParams k t) (C : GridClass P) :
    classMod P C < P.rowPeriod (classRow P C) := by
  induction C using Quotient.ind with
  | _ u =>
    exact Nat.mod_lt _ (by have := P.twelve_le_rowPeriod u.row; omega)

/-- The subset of classes in `W` belonging to row `i`. -/
def rowClasses {k t : ℕ} (P : GridCompParams k t) (W : Finset (GridClass P)) (i : Fin k) :
    Finset (GridClass P) :=
  W.filter fun C ↦ classRow P C = i

/-- Membership characterization for `rowClasses`. -/
theorem mem_rowClasses {k t : ℕ} (P : GridCompParams k t) {W : Finset (GridClass P)}
    {i : Fin k} {C : GridClass P} :
    C ∈ rowClasses P W i ↔ C ∈ W ∧ classRow P C = i := by
  simp [rowClasses]

/-- Sum of `rowClasses` cardinalities over all rows equals `W.card`. -/
theorem sum_card_rowClasses {k t : ℕ} (P : GridCompParams k t) (W : Finset (GridClass P)) :
    ∑ i : Fin k, (rowClasses P W i).card = W.card := by
  simpa [rowClasses] using
    (Finset.card_eq_sum_card_fiberwise (f := classRow P) (s := W)
      (t := (Finset.univ : Finset (Fin k))) (fun _ _ ↦ Finset.mem_univ _)).symm

/-- Monotonicity of `rowClasses`. -/
theorem rowClasses_subset_of_subset {k t : ℕ} (P : GridCompParams k t)
    {W₁ W₂ : Finset (GridClass P)} (hsub : W₁ ⊆ W₂) (i : Fin k) :
    rowClasses P W₁ i ⊆ rowClasses P W₂ i :=
  Finset.filter_subset_filter (fun C ↦ classRow P C = i) hsub

/-- Cyclic row shift `i + d (mod k)`. -/
def rowShift {k : ℕ} (hk : 0 < k) (i : Fin k) (d : ℕ) : Fin k :=
  ⟨(i.val + d) % k, Nat.mod_lt _ hk⟩

/-- Value of `rowShift`. -/
theorem rowShift_val {k : ℕ} (hk : 0 < k) (i : Fin k) (d : ℕ) :
    (rowShift hk i d).val = (i.val + d) % k := by
  rfl

/-- `rowShift` by `0` is identity. -/
theorem rowShift_zero {k : ℕ} (hk : 0 < k) (i : Fin k) : rowShift hk i 0 = i := by
  ext; simp [rowShift, Nat.mod_eq_of_lt i.isLt]

/-- `rowShift` is additive in the shift amount. -/
theorem rowShift_add {k : ℕ} (hk : 0 < k) (i : Fin k) (a b : ℕ) :
    rowShift hk (rowShift hk i a) b = rowShift hk i (a + b) := by
  ext; simp only [rowShift_val, Nat.mod_add_mod, add_assoc]

/-- `rowShift hk i 1 = rowDown hk i`. -/
theorem rowShift_one {k : ℕ} (hk : 0 < k) (i : Fin k) : rowShift hk i 1 = rowDown hk i := by
  ext; rw [rowShift_val, rowDown_val]

/-- `rowShift` is injective on `[0, k)`. -/
theorem rowShift_inj_of_lt {k : ℕ} (hk : 0 < k) (i : Fin k) {a b : ℕ}
    (ha : a < k) (hb : b < k) (heq : rowShift hk i a = rowShift hk i b) : a = b := by
  have hv := congrArg Fin.val heq
  simp only [rowShift_val] at hv
  have hi := i.isLt
  by_cases h1 : i.val + a < k <;> by_cases h2 : i.val + b < k
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
  · have hm : (i.val + b) % k = i.val + b - k := by
      have h : i.val + b = (i.val + b - k) + k := by omega
      calc (i.val + b) % k = ((i.val + b - k) + k) % k := congrArg (· % k) h
        _ = (i.val + b - k) % k := Nat.add_mod_right _ _
        _ = i.val + b - k := Nat.mod_eq_of_lt (by omega)
    rw [Nat.mod_eq_of_lt h1, hm] at hv; omega
  · have hm : (i.val + a) % k = i.val + a - k := by
      have h : i.val + a = (i.val + a - k) + k := by omega
      calc (i.val + a) % k = ((i.val + a - k) + k) % k := congrArg (· % k) h
        _ = (i.val + a - k) % k := Nat.add_mod_right _ _
        _ = i.val + a - k := Nat.mod_eq_of_lt (by omega)
    rw [hm, Nat.mod_eq_of_lt h2] at hv; omega
  · have hma : (i.val + a) % k = i.val + a - k := by
      have h : i.val + a = (i.val + a - k) + k := by omega
      calc (i.val + a) % k = ((i.val + a - k) + k) % k := congrArg (· % k) h
        _ = (i.val + a - k) % k := Nat.add_mod_right _ _
        _ = i.val + a - k := Nat.mod_eq_of_lt (by omega)
    have hmb : (i.val + b) % k = i.val + b - k := by
      have h : i.val + b = (i.val + b - k) + k := by omega
      calc (i.val + b) % k = ((i.val + b - k) + k) % k := congrArg (· % k) h
        _ = (i.val + b - k) % k := Nat.add_mod_right _ _
        _ = i.val + b - k := Nat.mod_eq_of_lt (by omega)
    rw [hma, hmb] at hv; omega

/-- Positivity of `P.fullPeriod`. -/
theorem GridCompParams.fullPeriod_pos {k t : ℕ} (P : GridCompParams k t) : 0 < P.fullPeriod := by
  have h2 := P.two_mul_intLen
  have hi := P.intLen_ge
  have hk := P.hk
  have hpow : 0 < (4 * k) ^ k := pow_pos (by omega) k
  nlinarith

/-- `4 * k` divides `P.rowPeriod i`. -/
theorem GridCompParams.four_k_dvd_rowPeriod {k t : ℕ} (P : GridCompParams k t) (i : Fin k) :
    4 * k ∣ P.rowPeriod i := by
  rw [P.rowPeriod_eq]
  exact dvd_mul_right _ _

/-- `4 * k` divides `P.fullPeriod`. -/
theorem GridCompParams.four_k_dvd_fullPeriod {k t : ℕ} (P : GridCompParams k t) :
    4 * k ∣ P.fullPeriod := by
  rw [P.fullPeriod_eq]
  exact dvd_mul_right _ _

/-- `P.p s` divides `P.rowPeriod i` whenever `s = rowShift i u` for some `u : Fin (t + 1)`. -/
theorem GridCompParams.p_dvd_rowPeriod_of_shift {k t : ℕ} (P : GridCompParams k t) (i : Fin k)
    (u : Fin (t + 1)) :
    P.p ⟨(i.val + u.val) % k, Nat.mod_lt _ (by have := P.hk; omega)⟩ ∣ P.rowPeriod i := by
  rw [P.rowPeriod_eq]
  exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ u)) _

/-- `P.p s` divides `P.rowPeriod i` iff `s = rowShift i u` for some `u : Fin (t + 1)`. -/
theorem GridCompParams.p_dvd_rowPeriod_iff {k t : ℕ} (P : GridCompParams k t) (s i : Fin k) :
    P.p s ∣ P.rowPeriod i ↔
      ∃ u : Fin (t + 1), (i.val + u.val) % k = s.val := by
  constructor
  · intro hdvd
    by_contra hno
    push Not at hno
    have hcop_prod : Nat.Coprime (P.p s)
        (∏ u : Fin (t + 1), P.p ⟨(i.val + u.val) % k, Nat.mod_lt _ (by have := P.hk; omega)⟩) :=
      Nat.Coprime.prod_right fun u _ ↦
        P.hp_cop s _ fun heq ↦ hno u (congrArg Fin.val heq).symm
    have hcop : Nat.Coprime (P.p s) (P.rowPeriod i) := by
      rw [P.rowPeriod_eq]
      exact (P.hp_cop_f s).symm.mul_right hcop_prod
    have hle1 : P.p s ∣ 1 := by
      have h1 : P.p s ∣ Nat.gcd (P.p s) (P.rowPeriod i) := Nat.dvd_gcd dvd_rfl hdvd
      rwa [hcop.gcd_eq_one] at h1
    have hge := P.hp_ge s
    have hk := P.hk
    have := Nat.le_of_dvd (by decide) hle1
    omega
  · rintro ⟨u, hu⟩
    have hfin : s = ⟨(i.val + u.val) % k, Nat.mod_lt _ (by have := P.hk; omega)⟩ :=
      Fin.ext hu.symm
    rw [hfin]
    exact P.p_dvd_rowPeriod_of_shift i u

/-- Helper: if `a % m_i = b % m_i` for pairwise coprime moduli `m_i` (`i ∈ s`), then
`a % (∏ i ∈ s, m_i) = b % (∏ i ∈ s, m_i)`. -/
theorem mod_eq_prod_of_pairwise_coprime {ι : Type*} (s : Finset ι)
    (m : ι → ℕ) (a b : ℕ)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (m i) (m j))
    (hmod : ∀ i ∈ s, a % m i = b % m i) :
    a % (∏ i ∈ s, m i) = b % (∏ i ∈ s, m i) := by
  have hle : ∀ x y : ℕ, y ≤ x → (∀ i ∈ s, x % m i = y % m i) →
      x % (∏ i ∈ s, m i) = y % (∏ i ∈ s, m i) := by
    intro x y hyx hxy
    have hdvd : (∏ i ∈ s, m i) ∣ x - y := by
      apply prod_dvd_of_pairwise_coprime s m (x - y) hcop
      intro i hi
      exact (Nat.modEq_iff_dvd' hyx).1 (hxy i hi).symm
    exact ((Nat.modEq_iff_dvd' hyx).2 hdvd).symm
  rcases le_total b a with h | h
  · exact hle a b h hmod
  · exact (hle b a h fun i hi ↦ (hmod i hi).symm).symm

/-- Helper: `P.p s ∣ P.fullPeriod`. -/
theorem GridCompParams.p_dvd_fullPeriod {k t : ℕ} (P : GridCompParams k t) (s : Fin k) :
    P.p s ∣ P.fullPeriod := by
  rw [P.fullPeriod_eq]
  exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ s)) _

/-- Helper: `6 * k * (2 * k - 1) < P.rowPeriod r` for every `P : GridCompParams k t` and row `r`
(used by `pinning_bound` in Section 6.2). -/
theorem GridCompParams.six_k_mul_diam_lt_rowPeriod {k t : ℕ} (P : GridCompParams k t) (r : Fin k) :
    6 * k * (2 * k - 1) < P.rowPeriod r := by
  have hk := P.hk
  have ht1 := P.ht1
  have hprod : (4 * k) ^ 2 ≤ ∏ s : Fin (t + 1),
      P.p ⟨(r.val + s.val) % k, Nat.mod_lt _ (by omega)⟩ := by
    have h2 : (4 * k) ^ (t + 1) ≤ ∏ s : Fin (t + 1),
        P.p ⟨(r.val + s.val) % k, Nat.mod_lt _ (by omega)⟩ := by
      calc (4 * k) ^ (t + 1) = ∏ _s : Fin (t + 1), (4 * k) := by simp
        _ ≤ ∏ s : Fin (t + 1), P.p ⟨(r.val + s.val) % k, Nat.mod_lt _ (by omega)⟩ :=
          Finset.prod_le_prod fun s _ ↦ P.hp_ge _
    exact (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ t + 1)).trans h2
  have hP : 4 * k * (4 * k) ^ 2 ≤ P.rowPeriod r := by
    rw [P.rowPeriod_eq]
    exact Nat.mul_le_mul_left (4 * k) hprod
  have hsub : 6 * k * (2 * k - 1) ≤ 12 * k ^ 2 := by
    have : 2 * k - 1 ≤ 2 * k := Nat.sub_le _ _
    calc 6 * k * (2 * k - 1) ≤ 6 * k * (2 * k) := Nat.mul_le_mul_left _ this
      _ = 12 * k ^ 2 := by ring
  nlinarith

end GridClasses

/-! ### Torus `t`-virtual cordons, Proposition 4.9, and `lem:separator-move-when-some-are-fixed` -/

section TorusCordons

/-- A **torus `t`-virtual cordon** for a set `W` of `gridComp P`-equivalence classes is a tuple of
column coordinates `y : Fin k → ℕ` (mod `P.fullPeriod`) such that:
1. every row `i` has at least one class in `W`,
2. on every row `i` containing a unique class `C` of `W`, `y i ≡ classMod P C (mod P.rowPeriod i)`,
3. all pairs `(y i, y j)` lie within circular distance `2 * k - 1` modulo `P.fullPeriod`. -/
@[expose] def IsTorusCordon {k t : ℕ} (P : GridCompParams k t) (W : Finset (GridClass P))
    (y : Fin k → ℕ) : Prop :=
  (∀ i : Fin k, (rowClasses P W i).Nonempty) ∧
  (∀ (i : Fin k) (C : GridClass P), rowClasses P W i = {C} →
    y i % P.rowPeriod i = classMod P C) ∧
  (∀ i j : Fin k, torDist P.fullPeriod (y i) (y j) ≤ 2 * k - 1)

/-- Characterization of `IsTorusCordon`. -/
theorem isTorusCordon_iff {k t : ℕ} {P : GridCompParams k t} {W : Finset (GridClass P)}
    {y : Fin k → ℕ} :
    IsTorusCordon P W y ↔
      (∀ i : Fin k, (rowClasses P W i).Nonempty) ∧
      (∀ (i : Fin k) (C : GridClass P), rowClasses P W i = {C} →
        y i % P.rowPeriod i = classMod P C) ∧
      (∀ i j : Fin k, torDist P.fullPeriod (y i) (y j) ≤ 2 * k - 1) :=
  Iff.rfl

/-- A set `W` of `gridComp P`-equivalence classes is **`t`-critical** if it admits a torus
`t`-virtual cordon. -/
@[expose] def IsTCritical {k t : ℕ} (P : GridCompParams k t) (W : Finset (GridClass P)) : Prop :=
  ∃ y : Fin k → ℕ, IsTorusCordon P W y

/-- Characterization of `IsTCritical`. -/
theorem isTCritical_iff {k t : ℕ} {P : GridCompParams k t} {W : Finset (GridClass P)} :
    IsTCritical P W ↔ ∃ y : Fin k → ℕ, IsTorusCordon P W y :=
  Iff.rfl

/-- Monotonicity of `IsTorusCordon`: adding classes to `W` preserves any existing cordon `y`. -/
theorem IsTorusCordon.mono {k t : ℕ} {P : GridCompParams k t} {W₁ W₂ : Finset (GridClass P)}
    {y : Fin k → ℕ} (hsub : W₁ ⊆ W₂) (hy : IsTorusCordon P W₁ y) :
    IsTorusCordon P W₂ y := by
  refine ⟨fun i ↦ (hy.1 i).mono (rowClasses_subset_of_subset P hsub i), fun i C hC ↦ ?_, hy.2.2⟩
  apply hy.2.1 i C
  have h1 : rowClasses P W₁ i ⊆ {C} := hC ▸ rowClasses_subset_of_subset P hsub i
  obtain ⟨C', hC'⟩ := hy.1 i
  have hEq : C' = C := Finset.mem_singleton.1 (h1 hC')
  subst hEq
  exact Finset.Subset.antisymm h1 (Finset.singleton_subset_iff.2 hC')

/-- Monotonicity of `IsTCritical`. -/
theorem IsTCritical.mono {k t : ℕ} {P : GridCompParams k t} {W₁ W₂ : Finset (GridClass P)}
    (hsub : W₁ ⊆ W₂) (hc : IsTCritical P W₁) : IsTCritical P W₂ :=
  let ⟨y, hy⟩ := hc; ⟨y, hy.mono hsub⟩

/-- Helper: if `W.card ≤ k + t` and every row of `W` is nonempty, then at most `t` rows have
`≥ 2` classes, and for every `s : Fin k` there is a single-class row `i` with
`P.p s ∣ P.rowPeriod i`. -/
theorem exists_single_row_of_card_le {k t : ℕ} (P : GridCompParams k t)
    {W : Finset (GridClass P)} (hcard : W.card ≤ k + t)
    (hne : ∀ i : Fin k, (rowClasses P W i).Nonempty) (s : Fin k) :
    ∃ (i : Fin k) (C : GridClass P), rowClasses P W i = {C} ∧ P.p s ∣ P.rowPeriod i := by
  have hk := P.hk
  have htk := P.htk
  let I₂ : Finset (Fin k) := Finset.univ.filter fun i ↦ 2 ≤ (rowClasses P W i).card
  have hI₂_le : I₂.card ≤ t := by
    have hsum : k + I₂.card ≤ ∑ i : Fin k, (rowClasses P W i).card := by
      have hterm : ∀ i : Fin k, (1 + if i ∈ I₂ then 1 else 0) ≤ (rowClasses P W i).card := by
        intro i
        have hpos : 1 ≤ (rowClasses P W i).card := Finset.card_pos.2 (hne i)
        by_cases hi : i ∈ I₂
        · simp only [hi, ↓reduceIte]
          exact (Finset.mem_filter.1 hi).2
        · simp only [hi, ↓reduceIte]; omega
      calc k + I₂.card
          = (∑ _i : Fin k, 1) + (∑ i : Fin k, if i ∈ I₂ then 1 else 0) := by
            simp [Finset.sum_ite_mem]
        _ = ∑ i : Fin k, (1 + if i ∈ I₂ then 1 else 0) := (Finset.sum_add_distrib).symm
        _ ≤ ∑ i : Fin k, (rowClasses P W i).card := Finset.sum_le_sum fun i _ ↦ hterm i
    rw [sum_card_rowClasses] at hsum
    omega
  -- The `t + 1` rows `r_u = (s + k - u) % k` (`u : Fin (t + 1)`) satisfy `P.p s ∣ P.rowPeriod r_u`
  let f : Fin (t + 1) → Fin k := fun u ↦
    ⟨(s.val + k - u.val) % k, Nat.mod_lt _ (by omega)⟩
  have hfinj : Function.Injective f := by
    intro a b hab
    have hv := congrArg Fin.val hab
    simp only [f] at hv
    have ha : a.val < k := by omega
    have hb : b.val < k := by omega
    have h1 : (s.val + k - a.val) % k = (s.val + k - b.val) % k := hv
    have hadd_a : ((s.val + k - a.val) % k + a.val) % k = s.val := by
      rw [Nat.mod_add_mod]
      have : s.val + k - a.val + a.val = s.val + k := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt s.isLt]
    have hadd_b : ((s.val + k - b.val) % k + b.val) % k = s.val := by
      rw [Nat.mod_add_mod]
      have : s.val + k - b.val + b.val = s.val + k := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt s.isLt]
    have hsame : rowShift (by omega) (f a) a.val = rowShift (by omega) (f a) b.val := by
      ext
      simp only [rowShift_val, f]
      rw [hadd_a, h1, hadd_b]
    exact Fin.ext (rowShift_inj_of_lt (by omega) (f a) ha hb hsame)
  let A : Finset (Fin k) := Finset.univ.image f
  have hA_card : A.card = t + 1 := by
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
  have hdiff_ne : (A \ I₂).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub := Finset.sdiff_eq_empty_iff_subset.1 hemp
    have := Finset.card_le_card hsub
    omega
  obtain ⟨i, hi⟩ := hdiff_ne
  obtain ⟨hiA, hiNot⟩ := Finset.mem_sdiff.1 hi
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 hiA
  have hcard1 : (rowClasses P W (f u)).card = 1 := by
    have hpos : 1 ≤ (rowClasses P W (f u)).card := Finset.card_pos.2 (hne (f u))
    have hlt2 : ¬ 2 ≤ (rowClasses P W (f u)).card := fun h ↦
      hiNot (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    omega
  obtain ⟨C, hC⟩ := Finset.card_eq_one.1 hcard1
  refine ⟨f u, C, hC, (P.p_dvd_rowPeriod_iff s (f u)).2 ⟨u, ?_⟩⟩
  simp only [f]
  rw [Nat.mod_add_mod]
  have : s.val + k - u.val + u.val = s.val + k := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt s.isLt]

/-- **Torus Proposition 4.9** (de Rezende–Fleming–Janett–Nordström–Pang 2024; `arXiv:2407.17947`,
Appendix D): if `W.card ≤ k + t`, then any two torus `t`-virtual cordons `y₁, y₂` for `W`
agree modulo `P.fullPeriod` on EVERY single-class row of `W` (and therefore differ by circular
distance at most `2 * (2 * k - 1)` on every row `r : Fin k`). -/
theorem torusCordon_agree_on_single_rows {k t : ℕ} (P : GridCompParams k t)
    {W : Finset (GridClass P)} (hcard : W.card ≤ k + t)
    {y₁ y₂ : Fin k → ℕ} (h₁ : IsTorusCordon P W y₁) (h₂ : IsTorusCordon P W y₂) :
    (∀ (i : Fin k) (C : GridClass P), rowClasses P W i = {C} →
      y₁ i % P.fullPeriod = y₂ i % P.fullPeriod) ∧
    (∀ r : Fin k, torDist P.fullPeriod (y₁ r) (y₂ r) ≤ 2 * (2 * k - 1)) := by
  have hk := P.hk
  have hJ : 0 < P.fullPeriod := P.fullPeriod_pos
  -- Step 1: On single-class rows, circular difference `δ i = (y₁ i % J + J - y₂ i % J) % J` is
  -- constant!
  let δ : Fin k → ℕ := fun i ↦ (y₁ i % P.fullPeriod + P.fullPeriod - y₂ i % P.fullPeriod) %
    P.fullPeriod
  have hδ_eq : ∀ (i j : Fin k) (Ci Cj : GridClass P),
      rowClasses P W i = {Ci} → rowClasses P W j = {Cj} → δ i = δ j := by
    intro i j Ci Cj hi hj
    have h4k_dvd : ∀ r C, rowClasses P W r = {C} → δ r % (4 * k) = 0 := by
      intro r C hr
      have hm1 : y₁ r % (4 * k) = classMod P C % (4 * k) := by
        rw [← Nat.mod_mod_of_dvd (y₁ r) (P.four_k_dvd_rowPeriod r), h₁.2.1 r C hr]
      have hm2 : y₂ r % (4 * k) = classMod P C % (4 * k) := by
        rw [← Nat.mod_mod_of_dvd (y₂ r) (P.four_k_dvd_rowPeriod r), h₂.2.1 r C hr]
      have h1' : (y₁ r % P.fullPeriod) % (4 * k) = (y₂ r % P.fullPeriod) % (4 * k) := by
        rw [Nat.mod_mod_of_dvd _ P.four_k_dvd_fullPeriod,
            Nat.mod_mod_of_dvd _ P.four_k_dvd_fullPeriod, hm1, hm2]
      have hsub : (y₁ r % P.fullPeriod + P.fullPeriod - y₂ r % P.fullPeriod) % (4 * k) = 0 := by
        have hlt1 := Nat.mod_lt (y₁ r) hJ
        have hlt2 := Nat.mod_lt (y₂ r) hJ
        have hge : y₂ r % P.fullPeriod ≤ y₁ r % P.fullPeriod + P.fullPeriod := by omega
        have hadd_mod : (y₁ r % P.fullPeriod + P.fullPeriod) % (4 * k) =
            (y₂ r % P.fullPeriod) % (4 * k) := by
          rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd P.four_k_dvd_fullPeriod, add_zero,
            Nat.mod_mod, h1']
        exact Nat.mod_eq_zero_of_dvd ((Nat.modEq_iff_dvd' hge).1 hadd_mod.symm)
      dsimp [δ]
      rw [Nat.mod_mod_of_dvd _ P.four_k_dvd_fullPeriod]
      exact hsub
    have hdist : torDist P.fullPeriod (δ i) (δ j) < 4 * k := by
      have hsub := torDist_sub_le hJ (y₁ i) (y₂ i) (y₁ j) (y₂ j)
      have hd1 := h₁.2.2 i j
      have hd2 := h₂.2.2 i j
      dsimp [δ]
      omega
    have hmod := torDist_eq_zero_of_dvd_and_lt hJ (by omega) P.four_k_dvd_fullPeriod
      ((h4k_dvd i Ci hi).trans (h4k_dvd j Cj hj).symm) hdist
    have hi_lt : δ i < P.fullPeriod := Nat.mod_lt _ hJ
    have hj_lt : δ j < P.fullPeriod := Nat.mod_lt _ hJ
    rwa [Nat.mod_eq_of_lt hi_lt, Nat.mod_eq_of_lt hj_lt] at hmod
  -- Step 2: Pick a witness single-class row `i₀`; show `δ i₀ = 0` via divisibility by `4k` and
  -- every `P.p s`!
  obtain ⟨i₀, C₀, hi₀, _⟩ := exists_single_row_of_card_le P hcard h₁.1 ⟨0, by omega⟩
  have hδ0_zero : δ i₀ = 0 := by
    have hmod_dvd : ∀ (r : Fin k) (C : GridClass P) (d : ℕ),
        rowClasses P W r = {C} → d ∣ P.rowPeriod r → d ∣ δ r := by
      intro r C d hr hd
      have hdJ : d ∣ P.fullPeriod := hd.trans (P.rowPeriod_dvd_fullPeriod r)
      have hm1 : (y₁ r % P.fullPeriod) % d = classMod P C % d := by
        rw [Nat.mod_mod_of_dvd _ hdJ, ← Nat.mod_mod_of_dvd (y₁ r) hd, h₁.2.1 r C hr]
      have hm2 : (y₂ r % P.fullPeriod) % d = classMod P C % d := by
        rw [Nat.mod_mod_of_dvd _ hdJ, ← Nat.mod_mod_of_dvd (y₂ r) hd, h₂.2.1 r C hr]
      have hlt2 := Nat.mod_lt (y₂ r) hJ
      have hge : y₂ r % P.fullPeriod ≤ y₁ r % P.fullPeriod + P.fullPeriod := by omega
      have hadd : (y₁ r % P.fullPeriod + P.fullPeriod) % d = (y₂ r % P.fullPeriod) % d := by
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdJ, add_zero, Nat.mod_mod, hm1, hm2]
      have hd1 : d ∣ y₁ r % P.fullPeriod + P.fullPeriod - y₂ r % P.fullPeriod :=
        (Nat.modEq_iff_dvd' hge).1 hadd.symm
      dsimp [δ]
      exact Nat.dvd_of_mod_eq_zero (by
        rw [Nat.mod_mod_of_dvd _ hdJ]
        exact Nat.mod_eq_zero_of_dvd hd1)
    have h4k : 4 * k ∣ δ i₀ := hmod_dvd i₀ C₀ (4 * k) hi₀ (P.four_k_dvd_rowPeriod i₀)
    have hps : ∀ s : Fin k, P.p s ∣ δ i₀ := by
      intro s
      obtain ⟨is, Cs, his, hdvd_s⟩ := exists_single_row_of_card_le P hcard h₁.1 s
      rw [hδ_eq i₀ is C₀ Cs hi₀ his]
      exact hmod_dvd is Cs (P.p s) his hdvd_s
    have hprod_dvd : (∏ s : Fin k, P.p s) ∣ δ i₀ :=
      prod_dvd_of_pairwise_coprime Finset.univ P.p (δ i₀)
        (fun a _ b _ hne ↦ P.hp_cop a b hne) (fun s _ ↦ hps s)
    have hcop_all : Nat.Coprime (4 * k) (∏ s : Fin k, P.p s) :=
      Nat.Coprime.prod_right fun s _ ↦ P.hp_cop_f s
    have hJ_dvd : P.fullPeriod ∣ δ i₀ := by
      rw [P.fullPeriod_eq]
      exact hcop_all.mul_dvd_of_dvd_of_dvd h4k hprod_dvd
    exact Nat.eq_zero_of_dvd_of_lt hJ_dvd (Nat.mod_lt _ hJ)
  -- Step 3: Conclude equality on all single-class rows and the global distance bound!
  have hsingle : ∀ (i : Fin k) (C : GridClass P), rowClasses P W i = {C} →
      y₁ i % P.fullPeriod = y₂ i % P.fullPeriod := by
    intro i C hi
    have hδi : δ i = 0 := (hδ_eq i i₀ C C₀ hi hi₀).trans hδ0_zero
    have hlt1 := Nat.mod_lt (y₁ i) hJ
    have hlt2 := Nat.mod_lt (y₂ i) hJ
    dsimp [δ] at hδi
    by_cases hle : y₂ i % P.fullPeriod ≤ y₁ i % P.fullPeriod
    · have heq : y₁ i % P.fullPeriod + P.fullPeriod - y₂ i % P.fullPeriod =
          (y₁ i % P.fullPeriod - y₂ i % P.fullPeriod) + P.fullPeriod := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hδi
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hδi
      omega
  refine ⟨hsingle, fun r ↦ ?_⟩
  have heq0 := hsingle i₀ C₀ hi₀
  have h0 : torDist P.fullPeriod (y₁ i₀) (y₂ i₀) = 0 := (torDist_eq_zero_iff hJ).2 heq0
  calc torDist P.fullPeriod (y₁ r) (y₂ r)
      ≤ torDist P.fullPeriod (y₁ r) (y₁ i₀) + torDist P.fullPeriod (y₁ i₀) (y₂ r) :=
        torDist_triangle hJ _ _ _
    _ ≤ torDist P.fullPeriod (y₁ r) (y₁ i₀) +
        (torDist P.fullPeriod (y₁ i₀) (y₂ i₀) + torDist P.fullPeriod (y₂ i₀) (y₂ r)) :=
        Nat.add_le_add_left (torDist_triangle hJ _ _ _) _
    _ ≤ (2 * k - 1) + (0 + (2 * k - 1)) := by
        rw [h0]
        exact Nat.add_le_add (h₁.2.2 r i₀) (Nat.add_le_add_left (h₂.2.2 i₀ r) 0)
    _ = 2 * (2 * k - 1) := by ring

/-- **Lemma `lem:separator-move-when-some-are-fixed`** (`arXiv:2407.17947`, Appendix D):
given a sequence `W 0, ..., W m` of `t`-critical sets with `(W i ∪ W (i + 1)).card ≤ k + t` for
every `i < m` and a set `I` of rows each holding one and the same unique class across all `W i`,
all torus `t`-virtual cordons of all `W i` agree modulo `P.fullPeriod` on every row in `I`; in
particular, if `I` is nonempty, every pair of cordons lies within circular distance
`2 * (2 * k - 1)`. -/
theorem separator_move_when_some_are_fixed {k t m : ℕ} (P : GridCompParams k t)
    (W : ℕ → Finset (GridClass P))
    (hcard : ∀ i ≤ m, (W i).card ≤ k + t)
    (hstep : ∀ i < m, (W i ∪ W (i + 1)).card ≤ k + t)
    (hcrit : ∀ i ≤ m, IsTCritical P (W i))
    (I : Finset (Fin k))
    (hI : ∀ r ∈ I, ∃ C : GridClass P, ∀ i ≤ m, rowClasses P (W i) r = {C}) :
    (∀ i ≤ m, ∀ j ≤ m, ∀ y₁ y₂,
      IsTorusCordon P (W i) y₁ → IsTorusCordon P (W j) y₂ →
      ∀ r ∈ I, y₁ r % P.fullPeriod = y₂ r % P.fullPeriod) ∧
    (I.Nonempty → ∀ i ≤ m, ∀ j ≤ m, ∀ y₁ y₂,
      IsTorusCordon P (W i) y₁ → IsTorusCordon P (W j) y₂ →
      ∀ r₁ r₂ : Fin k, torDist P.fullPeriod (y₁ r₁) (y₂ r₂) ≤ 2 * (2 * k - 1)) := by
  have hJ : 0 < P.fullPeriod := P.fullPeriod_pos
  obtain ⟨y₀, hy₀⟩ := hcrit 0 (Nat.zero_le m)
  have hagree0 : ∀ i ≤ m, ∀ y, IsTorusCordon P (W i) y →
      ∀ r ∈ I, y r % P.fullPeriod = y₀ r % P.fullPeriod := by
    intro i hi
    induction i with
    | zero =>
      intro y hy r hr
      obtain ⟨C, hC⟩ := hI r hr
      exact (torusCordon_agree_on_single_rows P (hcard 0 (Nat.zero_le m)) hy hy₀).1
        r C (hC 0 (Nat.zero_le m))
    | succ i ih =>
      intro y hy r hr
      obtain ⟨yi, hyi⟩ := hcrit i (by omega)
      have hyiU : IsTorusCordon P (W i ∪ W (i + 1)) yi := hyi.mono Finset.subset_union_left
      have hyU : IsTorusCordon P (W i ∪ W (i + 1)) y := hy.mono Finset.subset_union_right
      obtain ⟨C, hC⟩ := hI r hr
      have hrowU : rowClasses P (W i ∪ W (i + 1)) r = {C} := by
        ext x
        simp only [mem_rowClasses, Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro ⟨hx | hx, hxr⟩
          · exact Finset.mem_singleton.1 (hC i (by omega) ▸ (mem_rowClasses P).2 ⟨hx, hxr⟩)
          · exact Finset.mem_singleton.1 (hC (i + 1) hi ▸ (mem_rowClasses P).2 ⟨hx, hxr⟩)
        · rintro rfl
          have hmem : x ∈ rowClasses P (W i) r := by rw [hC i (by omega)]; simp
          exact ⟨Or.inl ((mem_rowClasses P).1 hmem).1, ((mem_rowClasses P).1 hmem).2⟩
      have hstep_eq : y r % P.fullPeriod = yi r % P.fullPeriod :=
        (torusCordon_agree_on_single_rows P (hstep i (by omega)) hyU hyiU).1 r C hrowU
      exact hstep_eq.trans (ih (by omega) yi hyi r hr)
  have hagree : ∀ i ≤ m, ∀ j ≤ m, ∀ y₁ y₂,
      IsTorusCordon P (W i) y₁ → IsTorusCordon P (W j) y₂ →
      ∀ r ∈ I, y₁ r % P.fullPeriod = y₂ r % P.fullPeriod :=
    fun i hi j hj y₁ y₂ hy₁ hy₂ r hr ↦
      (hagree0 i hi y₁ hy₁ r hr).trans (hagree0 j hj y₂ hy₂ r hr).symm
  refine ⟨hagree, fun ⟨r₀, hr₀⟩ i hi j hj y₁ y₂ hy₁ hy₂ r₁ r₂ ↦ ?_⟩
  have h0 : torDist P.fullPeriod (y₁ r₀) (y₂ r₀) = 0 :=
    (torDist_eq_zero_iff hJ).2 (hagree i hi j hj y₁ y₂ hy₁ hy₂ r₀ hr₀)
  calc torDist P.fullPeriod (y₁ r₁) (y₂ r₂)
      ≤ torDist P.fullPeriod (y₁ r₁) (y₁ r₀) + torDist P.fullPeriod (y₁ r₀) (y₂ r₂) :=
        torDist_triangle hJ _ _ _
    _ ≤ torDist P.fullPeriod (y₁ r₁) (y₁ r₀) +
        (torDist P.fullPeriod (y₁ r₀) (y₂ r₀) + torDist P.fullPeriod (y₂ r₀) (y₂ r₂)) :=
        Nat.add_le_add_left (torDist_triangle hJ _ _ _) _
    _ ≤ (2 * k - 1) + (0 + (2 * k - 1)) := by
        rw [h0]
        exact Nat.add_le_add (hy₁.2.2 r₁ r₀) (Nat.add_le_add_left (hy₂.2.2 r₀ r₂) 0)
    _ = 2 * (2 * k - 1) := by ring

end TorusCordons


end Papers.arxiv_2407_17947
