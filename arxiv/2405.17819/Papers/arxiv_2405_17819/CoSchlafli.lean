module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnab Char, T. Karthick, "An optimal
   chromatic bound for ($P_2+P_3$, gem)-free graphs", arXiv:2405.17819,
   https://arxiv.org/abs/2405.17819v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2405_17819.ClassC

/-!
# The Schläfli and Co-Schläfli Graphs (`k = 3` Extremal Graph)

This module constructs the 27-vertex Schläfli graph (`schlafliGraph`) and its complement, the
Co-Schläfli graph (`coSchlafliGraph := schlafliGraphᶜ`), via Schläfli's double-six model of the
27 lines on a smooth cubic surface (`E_i`, `G_i` for `i : Fin 6`, and `L_{ij}` for `0 ≤ i < j < 6`),
and proves under standard Lean axioms that `coSchlafliGraph` is `(P₂ + P₃, gem)`-free with
clique number `3` and chromatic number `6 = optChiBound 3`.

## Main declarations

- `CoSchlafliVert`, `card_coSchlafliVert`: 27-element vertex type of the 27 lines.
- `coSchlafliAdj`, `schlafliGraph`, `coSchlafliGraph`: skewness (`16`-regular Schläfli graph) and
  incidence (`10`-regular Co-Schläfli graph `schlafliGraphᶜ`).
- `isRegularOfDegree_schlafliGraph`, `isRegularOfDegree_coSchlafliGraph`: `16`-regularity of
  `schlafliGraph` and `10`-regularity of `coSchlafliGraph`.
- `existsUnique_common_neighbor_coSchlafliGraph`: every edge of `coSchlafliGraph` has a unique
  common neighbor.
- `cliqueNum_coSchlafliGraph`, `isP2P3GemFree_coSchlafliGraph`: `ω(coSchlafliGraph) = 3` and
  `(P₂ + P₃, gem)`-freeness via automorphism edge-transitivity (`swapEG`, `permSymm`,
  `cremonaTopThree`).
- `colorable_six_coSchlafliGraph`, `not_colorable_five_coSchlafliGraph`,
  `chromaticNumber_coSchlafliGraph`, `chromaticNumber_coSchlafliGraph_eq_optChiBound`:
  `χ(coSchlafliGraph) = 6 = optChiBound 3`.

## Source correspondence

- **Section 1, line 88**: definition of `coSchlafliGraph` as the complement of the 16-regular
  Schläfli graph on 27 vertices.
- **Section 1, line 137 (`\label{optchrombd}`, `k = 3`)**: `coSchlafliGraph` attains
  `ω(G₃) = 3` and `χ(G₃) = 6 = φ(3)` inside the `(P₂ + P₃, gem)`-free class.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_17819

open SimpleGraph Function

/-! ### 1. Carrier `CoSchlafliVert`, Schläfli Graph, and Co-Schläfli Graph -/

/-- Vertex carrier of the Schläfli and Co-Schläfli graphs, modeling the `27 = 6 + 6 + 15` lines
on a smooth cubic surface (`lineE i`, `lineG i` for `i : Fin 6`, and `lineL p` for ordered pairs
`p.1 < p.2` in `Fin 6`). -/
inductive CoSchlafliVert : Type
  | /-- Exceptional line `E_i` (`i : Fin 6`) of the first half of Schläfli's double-six. -/
    lineE (i : Fin 6)
  | /-- Conic line `G_i` (`i : Fin 6`) of the second half of Schläfli's double-six. -/
    lineG (i : Fin 6)
  | /-- Residual line `L_{ij}` indexed by an ordered pair `p.1 < p.2` in `Fin 6`. -/
    lineL (p : { p : Fin 6 × Fin 6 // p.1 < p.2 })
  deriving DecidableEq

instance instInhabitedCoSchlafliVert : Inhabited CoSchlafliVert := ⟨.lineE 0⟩

private abbrev PairSix := { p : Fin 6 × Fin 6 // p.1 < p.2 }

/-- Equivalence `CoSchlafliVert ≃ Fin 6 ⊕ Fin 6 ⊕ { p : Fin 6 × Fin 6 // p.1 < p.2 }`. -/
def coSchlafliVertEquiv :
    CoSchlafliVert ≃ Fin 6 ⊕ Fin 6 ⊕ { p : Fin 6 × Fin 6 // p.1 < p.2 } where
  toFun
    | .lineE i => .inl i
    | .lineG i => .inr (.inl i)
    | .lineL p => .inr (.inr p)
  invFun
    | .inl i => .lineE i
    | .inr (.inl i) => .lineG i
    | .inr (.inr p) => .lineL p
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with i | (i | p) <;> rfl

instance instFintypeCoSchlafliVert : Fintype CoSchlafliVert :=
  Fintype.ofEquiv _ coSchlafliVertEquiv.symm

/-- `CoSchlafliVert` has `27` vertices. -/
@[simp]
theorem card_coSchlafliVert : Fintype.card CoSchlafliVert = 27 := by
  have h15 : Fintype.card PairSix = 15 := by decide
  rw [Fintype.card_congr coSchlafliVertEquiv, Fintype.card_sum, Fintype.card_sum,
    Fintype.card_fin, h15]

/-- Incidence relation on the 27 lines of a smooth cubic surface. -/
@[expose]
def coSchlafliAdj : CoSchlafliVert → CoSchlafliVert → Prop
  | .lineE _, .lineE _ => False
  | .lineG _, .lineG _ => False
  | .lineE i, .lineG j => i ≠ j
  | .lineG i, .lineE j => i ≠ j
  | .lineE i, .lineL p => i = p.1.1 ∨ i = p.1.2
  | .lineL p, .lineE i => i = p.1.1 ∨ i = p.1.2
  | .lineG i, .lineL p => i = p.1.1 ∨ i = p.1.2
  | .lineL p, .lineG i => i = p.1.1 ∨ i = p.1.2
  | .lineL p, .lineL q =>
      p.1.1 ≠ q.1.1 ∧ p.1.1 ≠ q.1.2 ∧ p.1.2 ≠ q.1.1 ∧ p.1.2 ≠ q.1.2

instance instDecidableRelCoSchlafliAdj : DecidableRel coSchlafliAdj
  | .lineE _, .lineE _ => isFalse not_false
  | .lineG _, .lineG _ => isFalse not_false
  | .lineE i, .lineG j => inferInstanceAs (Decidable (i ≠ j))
  | .lineG i, .lineE j => inferInstanceAs (Decidable (i ≠ j))
  | .lineE i, .lineL p => inferInstanceAs (Decidable (i = p.1.1 ∨ i = p.1.2))
  | .lineL p, .lineE i => inferInstanceAs (Decidable (i = p.1.1 ∨ i = p.1.2))
  | .lineG i, .lineL p => inferInstanceAs (Decidable (i = p.1.1 ∨ i = p.1.2))
  | .lineL p, .lineG i => inferInstanceAs (Decidable (i = p.1.1 ∨ i = p.1.2))
  | .lineL p, .lineL q =>
      inferInstanceAs (Decidable (p.1.1 ≠ q.1.1 ∧ p.1.1 ≠ q.1.2 ∧ p.1.2 ≠ q.1.1 ∧ p.1.2 ≠ q.1.2))

theorem coSchlafliAdj_symm {u v : CoSchlafliVert} (h : coSchlafliAdj u v) :
    coSchlafliAdj v u := by
  cases u <;> cases v <;> simp only [coSchlafliAdj] at h ⊢
  · exact h.symm
  · exact h
  · exact h.symm
  · exact h
  · exact h
  · exact h
  · exact ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩

theorem coSchlafliAdj_irrefl (u : CoSchlafliVert) : ¬ coSchlafliAdj u u := by
  cases u <;> simp [coSchlafliAdj]

/-- The 16-regular **Schläfli graph** on 27 vertices: two distinct lines are adjacent iff they are
skew (`¬ coSchlafliAdj u v`). -/
@[expose]
def schlafliGraph : SimpleGraph CoSchlafliVert where
  Adj u v := u ≠ v ∧ ¬ coSchlafliAdj u v
  symm := by exact ⟨fun _ _ h ↦ ⟨h.1.symm, fun hc ↦ h.2 (coSchlafliAdj_symm hc)⟩⟩
  loopless := by exact ⟨fun _ h ↦ h.1 rfl⟩

lemma schlafliGraph_def :
    schlafliGraph =
      { Adj := fun u v ↦ u ≠ v ∧ ¬ coSchlafliAdj u v
        symm := by exact ⟨fun _ _ h ↦ ⟨h.1.symm, fun hc ↦ h.2 (coSchlafliAdj_symm hc)⟩⟩
        loopless := by exact ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

@[simp, grind =]
theorem schlafliGraph_adj (u v : CoSchlafliVert) :
    schlafliGraph.Adj u v ↔ u ≠ v ∧ ¬ coSchlafliAdj u v := Iff.rfl

instance instDecidableRelSchlafliGraph : DecidableRel schlafliGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ ¬ coSchlafliAdj u v))

/-- The **Co-Schläfli graph** on 27 vertices, defined directly as the complement `schlafliGraphᶜ`
of the 16-regular Schläfli graph. -/
@[expose]
def coSchlafliGraph : SimpleGraph CoSchlafliVert :=
  schlafliGraphᶜ

lemma coSchlafliGraph_def : coSchlafliGraph = schlafliGraphᶜ := rfl

@[simp, grind =]
theorem coSchlafliGraph_adj (u v : CoSchlafliVert) :
    coSchlafliGraph.Adj u v ↔ coSchlafliAdj u v := by
  rw [coSchlafliGraph_def, compl_adj, schlafliGraph_adj]
  refine ⟨fun h ↦ by tauto, fun h ↦ ⟨fun heq ↦ coSchlafliAdj_irrefl u (heq ▸ h), fun hc ↦ hc.2 h⟩⟩

instance instDecidableRelCoSchlafliGraph : DecidableRel coSchlafliGraph.Adj :=
  fun u v ↦ decidable_of_iff (coSchlafliAdj u v) (coSchlafliGraph_adj u v).symm

/-! ### 2. Explicit Automorphisms (`swapEG`, `permSymm`, `cremonaTopThree`) & Edge Transitivity -/

private def mkPair (i j : Fin 6) (hij : i ≠ j) : PairSix :=
  if h : i < j then ⟨(i, j), h⟩
  else ⟨(j, i), lt_of_le_of_ne (not_lt.mp h) hij.symm⟩

private def memPair (k : Fin 6) (p : PairSix) : Prop :=
  k = p.1.1 ∨ k = p.1.2

private instance instDecidableMemPair (k : Fin 6) (p : PairSix) : Decidable (memPair k p) :=
  inferInstanceAs (Decidable (k = p.1.1 ∨ k = p.1.2))

private lemma memPair_mkPair {k i j : Fin 6} (hij : i ≠ j) :
    memPair k (mkPair i j hij) ↔ k = i ∨ k = j := by
  dsimp [memPair, mkPair]
  split_ifs <;> tauto

private lemma pair_ext_of_memPair {p q : PairSix} (h : ∀ k : Fin 6, memPair k p ↔ memPair k q) :
    p = q := by
  rcases p with ⟨⟨a, b⟩, hab⟩
  rcases q with ⟨⟨c, d⟩, hcd⟩
  have hab' : a.val < b.val := hab
  have hcd' : c.val < d.val := hcd
  have ha : a.val = c.val ∨ a.val = d.val :=
    ((h a).mp (Or.inl rfl)).imp (congrArg Fin.val) (congrArg Fin.val)
  have hb : b.val = c.val ∨ b.val = d.val :=
    ((h b).mp (Or.inr rfl)).imp (congrArg Fin.val) (congrArg Fin.val)
  have h1 : a.val = c.val := by omega
  have h2 : b.val = d.val := by omega
  exact Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2))

private lemma mkPair_eq_of_mem {i j : Fin 6} (hij : i ≠ j) {p : PairSix}
    (hi : memPair i p) (hj : memPair j p) : mkPair i j hij = p := by
  apply pair_ext_of_memPair
  intro k
  rw [memPair_mkPair]
  rcases p with ⟨⟨a, b⟩, hab⟩
  dsimp [memPair] at hi hj ⊢
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact absurd rfl hij
  · rfl
  · exact Or.comm
  · exact absurd rfl hij

private lemma lineL_adj_iff_not_exists_memPair {p q : PairSix} :
    coSchlafliAdj (.lineL p) (.lineL q) ↔ ∀ k : Fin 6, ¬ (memPair k p ∧ memPair k q) := by
  dsimp [coSchlafliAdj, memPair]
  constructor
  · rintro ⟨h11, h12, h21, h22⟩ k ⟨hp, hq⟩
    rcases hp with rfl | rfl <;> rcases hq with h | h
    · exact h11 h
    · exact h12 h
    · exact h21 h
    · exact h22 h
  · intro h
    refine ⟨fun e ↦ h p.1.1 ⟨Or.inl rfl, Or.inl e⟩,
      fun e ↦ h p.1.1 ⟨Or.inl rfl, Or.inr e⟩,
      fun e ↦ h p.1.2 ⟨Or.inr rfl, Or.inl e⟩,
      fun e ↦ h p.1.2 ⟨Or.inr rfl, Or.inr e⟩⟩

/-- Double-six swap automorphism `E_i ↔ G_i` of `coSchlafliGraph`. -/
def swapEG : coSchlafliGraph ≃g coSchlafliGraph where
  toFun
    | .lineE i => .lineG i
    | .lineG i => .lineE i
    | .lineL p => .lineL p
  invFun
    | .lineE i => .lineG i
    | .lineG i => .lineE i
    | .lineL p => .lineL p
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl
  map_rel_iff' {x y} := by
    cases x <;> cases y <;> simp [coSchlafliGraph_adj, coSchlafliAdj]

private lemma swapEG_apply_lineE (i : Fin 6) : swapEG (.lineE i) = .lineG i := rfl
private lemma swapEG_apply_lineG (i : Fin 6) : swapEG (.lineG i) = .lineE i := rfl
private lemma swapEG_apply_lineL (p : PairSix) : swapEG (.lineL p) = .lineL p := rfl

private def permSymmFun (σ : Equiv.Perm (Fin 6)) : CoSchlafliVert → CoSchlafliVert
  | .lineE i => .lineE (σ i)
  | .lineG i => .lineG (σ i)
  | .lineL p => .lineL (mkPair (σ p.1.1) (σ p.1.2) (σ.injective.ne p.2.ne))

private lemma permSymmFun_inv (σ : Equiv.Perm (Fin 6)) (x : CoSchlafliVert) :
    permSymmFun σ.symm (permSymmFun σ x) = x := by
  cases x with
  | lineE i => simp [permSymmFun]
  | lineG i => simp [permSymmFun]
  | lineL p =>
    dsimp [permSymmFun]
    apply congrArg CoSchlafliVert.lineL
    apply pair_ext_of_memPair
    intro k
    rw [memPair_mkPair]
    have hmem : memPair (σ k) (mkPair (σ p.1.1) (σ p.1.2) (σ.injective.ne p.2.ne)) ↔
        k = p.1.1 ∨ k = p.1.2 := by
      rw [memPair_mkPair, σ.injective.eq_iff, σ.injective.eq_iff]
    rcases h : mkPair (σ p.1.1) (σ p.1.2) (σ.injective.ne p.2.ne) with ⟨⟨u, v⟩, huv⟩
    rw [h] at hmem
    dsimp [memPair] at hmem ⊢
    exact ⟨fun hk ↦ hmem.mp (hk.imp (fun e ↦ σ.apply_symm_apply u ▸ congrArg σ e)
        (fun e ↦ σ.apply_symm_apply v ▸ congrArg σ e)),
      fun hk ↦ (hmem.mpr hk).imp (fun e ↦ σ.symm_apply_apply k ▸ congrArg σ.symm e)
        (fun e ↦ σ.symm_apply_apply k ▸ congrArg σ.symm e)⟩

/-- Symmetric-group automorphism `permSymm σ` (`σ : Equiv.Perm (Fin 6)`) of `coSchlafliGraph`. -/
def permSymm (σ : Equiv.Perm (Fin 6)) : coSchlafliGraph ≃g coSchlafliGraph where
  toFun := permSymmFun σ
  invFun := permSymmFun σ.symm
  left_inv := permSymmFun_inv σ
  right_inv x := by simpa using permSymmFun_inv σ.symm x
  map_rel_iff' {x y} := by
    have hEL : ∀ (i : Fin 6) (p : PairSix),
        memPair (σ i) (mkPair (σ p.1.1) (σ p.1.2) (σ.injective.ne p.2.ne)) ↔
          i = p.1.1 ∨ i = p.1.2 := fun i p ↦ by
      rw [memPair_mkPair, σ.injective.eq_iff, σ.injective.eq_iff]
    simp only [coSchlafliGraph_adj]
    cases x with
    | lineE i => cases y with
      | lineE j => simp [permSymmFun, coSchlafliAdj]
      | lineG j => simp [permSymmFun, coSchlafliAdj, σ.injective.ne_iff]
      | lineL p => exact hEL i p
    | lineG i => cases y with
      | lineE j => simp [permSymmFun, coSchlafliAdj, σ.injective.ne_iff]
      | lineG j => simp [permSymmFun, coSchlafliAdj]
      | lineL p => exact hEL i p
    | lineL p => cases y with
      | lineE j => exact hEL j p
      | lineG j => exact hEL j p
      | lineL q =>
        dsimp [permSymmFun]
        rw [lineL_adj_iff_not_exists_memPair, lineL_adj_iff_not_exists_memPair]
        refine ⟨fun h k ⟨hp, hq⟩ ↦ h (σ k) ?_, fun h k ⟨hp, hq⟩ ↦ h (σ.symm k) ?_⟩
        · rw [memPair_mkPair, memPair_mkPair]
          exact ⟨hp.imp (congrArg σ) (congrArg σ), hq.imp (congrArg σ) (congrArg σ)⟩
        · rw [memPair_mkPair] at hp hq
          exact ⟨hp.imp (fun e ↦ (congrArg σ.symm e).trans (σ.symm_apply_apply _))
              (fun e ↦ (congrArg σ.symm e).trans (σ.symm_apply_apply _)),
            hq.imp (fun e ↦ (congrArg σ.symm e).trans (σ.symm_apply_apply _))
              (fun e ↦ (congrArg σ.symm e).trans (σ.symm_apply_apply _))⟩

private def cremonaTopThreeFun : CoSchlafliVert → CoSchlafliVert
  | .lineE 0 => .lineE 0
  | .lineE 1 => .lineE 1
  | .lineE 2 => .lineE 2
  | .lineE 3 => .lineL ⟨(4, 5), by decide⟩
  | .lineE 4 => .lineL ⟨(3, 5), by decide⟩
  | .lineE 5 => .lineL ⟨(3, 4), by decide⟩
  | .lineG 0 => .lineL ⟨(1, 2), by decide⟩
  | .lineG 1 => .lineL ⟨(0, 2), by decide⟩
  | .lineG 2 => .lineL ⟨(0, 1), by decide⟩
  | .lineG 3 => .lineG 3
  | .lineG 4 => .lineG 4
  | .lineG 5 => .lineG 5
  | .lineL p =>
      if p.1 = (0, 1) then .lineG 2
      else if p.1 = (0, 2) then .lineG 1
      else if p.1 = (1, 2) then .lineG 0
      else if p.1 = (3, 4) then .lineE 5
      else if p.1 = (3, 5) then .lineE 4
      else if p.1 = (4, 5) then .lineE 3
      else .lineL p

private lemma cremonaTopThreeFun_involutive : Involutive cremonaTopThreeFun := by
  intro x; revert x; decide

/-- Cremona involution on `S = {3, 4, 5}` (`Sᶜ = {0, 1, 2}`): swaps `E_s ↔ L_{S \ {s}}` for
`s ∈ S`, swaps `G_r ↔ L_{Sᶜ \ {r}}` for `r ∈ Sᶜ`, and fixes the remaining 15 lines. -/
def cremonaTopThree : coSchlafliGraph ≃g coSchlafliGraph where
  toFun := cremonaTopThreeFun
  invFun := cremonaTopThreeFun
  left_inv := cremonaTopThreeFun_involutive
  right_inv := cremonaTopThreeFun_involutive
  map_rel_iff' {x y} := by
    simp only [coSchlafliGraph_adj]
    cases x with
    | lineE i => cases y with
      | lineE j => revert i j; decide | lineG j => revert i j; decide
      | lineL q => revert i q; decide
    | lineG i => cases y with
      | lineE j => revert i j; decide | lineG j => revert i j; decide
      | lineL q => revert i q; decide
    | lineL p => cases y with
      | lineE j => revert p j; decide | lineG j => revert p j; decide
      | lineL q => revert p q; decide

private lemma cremonaTopThree_apply (x : CoSchlafliVert) :
    cremonaTopThree x = cremonaTopThreeFun x := rfl
private lemma permSymm_apply_lineE (σ : Equiv.Perm (Fin 6)) (i : Fin 6) :
    permSymm σ (.lineE i) = .lineE (σ i) := rfl
private lemma permSymm_apply_lineG (σ : Equiv.Perm (Fin 6)) (i : Fin 6) :
    permSymm σ (.lineG i) = .lineG (σ i) := rfl
private lemma permSymm_apply_lineL (σ : Equiv.Perm (Fin 6)) (p : PairSix) :
    permSymm σ (.lineL p) = .lineL (mkPair (σ p.1.1) (σ p.1.2) (σ.injective.ne p.2.ne)) := rfl

/-- `coSchlafliGraph` is vertex-transitive: every vertex maps to `.lineE 0` under an explicit
automorphism. -/
theorem exists_aut_apply_eq_lineE_zero (u : CoSchlafliVert) :
    ∃ φ : coSchlafliGraph ≃g coSchlafliGraph, φ u = .lineE 0 := by
  cases u with
  | lineE i =>
    exact ⟨permSymm (Equiv.swap i 0), by simp [permSymm_apply_lineE]⟩
  | lineG i =>
    refine ⟨swapEG.trans (permSymm (Equiv.swap i 0)), ?_⟩
    change permSymm (Equiv.swap i 0) (swapEG (.lineG i)) = .lineE 0
    simp [swapEG_apply_lineG, permSymm_apply_lineE]
  | lineL p =>
    let a := p.1.1
    let b := p.1.2
    let σ₁ : Equiv.Perm (Fin 6) := Equiv.swap a 3
    have hb3 : σ₁ b ≠ 3 := by
      intro h
      have : σ₁ b = σ₁ a := by simp [σ₁, h]
      exact p.2.ne (σ₁.injective this).symm
    let σ₂ : Equiv.Perm (Fin 6) := Equiv.swap (σ₁ b) 4
    let σ := σ₁.trans σ₂
    have ha34 : σ a = 3 := by
      change σ₂ (σ₁ a) = 3
      rw [Equiv.swap_apply_left a 3]
      exact Equiv.swap_apply_of_ne_of_ne hb3.symm (by decide)
    have hb34 : σ b = 4 := Equiv.swap_apply_left (σ₁ b) 4
    have hσL : permSymm σ (.lineL p) = .lineL ⟨(3, 4), by decide⟩ := by
      rw [permSymm_apply_lineL]
      apply congrArg CoSchlafliVert.lineL
      exact mkPair_eq_of_mem _ (Or.inl ha34) (Or.inr hb34)
    refine ⟨((permSymm σ).trans cremonaTopThree).trans (permSymm (Equiv.swap 5 0)), ?_⟩
    change permSymm (Equiv.swap 5 0) (cremonaTopThree (permSymm σ (.lineL p))) = .lineE 0
    rw [hσL, cremonaTopThree_apply]
    rfl

/-- `coSchlafliGraph` is arc-transitive (hence edge-transitive): every ordered adjacent pair
`(u, v)` maps to `(.lineE 0, .lineG 1)` under an explicit automorphism. -/
theorem exists_aut_apply_edge {u v : CoSchlafliVert} (huv : coSchlafliGraph.Adj u v) :
    ∃ φ : coSchlafliGraph ≃g coSchlafliGraph, φ u = .lineE 0 ∧ φ v = .lineG 1 := by
  obtain ⟨φ₁, hu⟩ := exists_aut_apply_eq_lineE_zero u
  have hadj : coSchlafliGraph.Adj (.lineE 0) (φ₁ v) := by
    rw [← hu]; exact φ₁.map_rel_iff.mpr huv
  rw [coSchlafliGraph_adj] at hadj
  rcases hw : φ₁ v with j | j | p
  · rw [hw] at hadj; exact False.elim hadj
  · rw [hw] at hadj
    have hj0 : j ≠ 0 := Ne.symm hadj
    let σ := Equiv.swap j 1
    refine ⟨φ₁.trans (permSymm σ), ?_, ?_⟩
    · change permSymm σ (φ₁ u) = .lineE 0
      rw [hu, permSymm_apply_lineE, Equiv.swap_apply_of_ne_of_ne hj0.symm (by decide)]
    · change permSymm σ (φ₁ v) = .lineG 1
      rw [hw, permSymm_apply_lineG, Equiv.swap_apply_left]
  · rw [hw] at hadj
    dsimp [coSchlafliAdj] at hadj
    have hp1 : p.1.1 = 0 := by
      rcases hadj with h | h
      · exact h.symm
      · have := p.2; omega
    have hp2_ne0 : p.1.2 ≠ 0 := by have := p.2; intro h; omega
    let σ₁ := Equiv.swap p.1.2 1
    have hσ₁0 : σ₁ 0 = 0 := Equiv.swap_apply_of_ne_of_ne hp2_ne0.symm (by decide)
    have hmapL : permSymm σ₁ (.lineL p) = .lineL ⟨(0, 1), by decide⟩ := by
      rw [permSymm_apply_lineL]
      apply congrArg CoSchlafliVert.lineL
      exact mkPair_eq_of_mem _ (Or.inl (by rw [hp1, hσ₁0])) (Or.inr (Equiv.swap_apply_left _ 1))
    let ψ := ((φ₁.trans (permSymm σ₁)).trans cremonaTopThree).trans (permSymm (Equiv.swap 2 1))
    refine ⟨ψ, ?_, ?_⟩
    · change permSymm (Equiv.swap 2 1) (cremonaTopThree (permSymm σ₁ (φ₁ u))) = .lineE 0
      rw [hu, permSymm_apply_lineE, hσ₁0, cremonaTopThree_apply]
      rfl
    · change permSymm (Equiv.swap 2 1) (cremonaTopThree (permSymm σ₁ (φ₁ v))) = .lineG 1
      rw [hw, hmapL, cremonaTopThree_apply]
      rfl

/-! ### 3. Regularity, Unique Common Neighbor, Clique Number, and `(P₂ + P₃, gem)`-Freeness -/

/-- `coSchlafliGraph` is `10`-regular. -/
theorem isRegularOfDegree_coSchlafliGraph : coSchlafliGraph.IsRegularOfDegree 10 := by
  have hdeg0 : coSchlafliGraph.degree (.lineE 0) = 10 := by decide
  intro u
  obtain ⟨φ, hu⟩ := exists_aut_apply_eq_lineE_zero u
  rw [← φ.degree_eq u, hu, hdeg0]

/-- `schlafliGraph` is `16`-regular. -/
theorem isRegularOfDegree_schlafliGraph : schlafliGraph.IsRegularOfDegree 16 := by
  have hdeg0 : schlafliGraph.degree (.lineE 0) = 16 := by decide
  intro u
  obtain ⟨φ, hu⟩ := exists_aut_apply_eq_lineE_zero u
  let φ' : schlafliGraph ≃g schlafliGraph :=
    { toEquiv := φ.toEquiv
      map_rel_iff' := fun {x y} ↦ by
        simp only [schlafliGraph_adj, ← coSchlafliGraph_adj]
        exact ⟨fun ⟨hne, hna⟩ ↦ ⟨fun e ↦ hne (congrArg φ e), mt φ.map_rel_iff.mpr hna⟩,
          fun ⟨hne, hna⟩ ↦ ⟨φ.injective.ne hne, mt φ.map_rel_iff.mp hna⟩⟩ }
  have hu' : φ' u = .lineE 0 := hu
  rw [← φ'.degree_eq u, hu', hdeg0]

/-- Every edge of `coSchlafliGraph` has a **unique** common neighbor. -/
theorem existsUnique_common_neighbor_coSchlafliGraph {u v : CoSchlafliVert}
    (huv : coSchlafliGraph.Adj u v) :
    ∃! w : CoSchlafliVert, coSchlafliGraph.Adj u w ∧ coSchlafliGraph.Adj v w := by
  have hbase : ∀ w : CoSchlafliVert,
      (coSchlafliGraph.Adj (.lineE 0) w ∧ coSchlafliGraph.Adj (.lineG 1) w) ↔
        w = .lineL ⟨(0, 1), by decide⟩ := by decide
  obtain ⟨φ, hu, hv⟩ := exists_aut_apply_edge huv
  refine ⟨φ.symm (.lineL ⟨(0, 1), by decide⟩), ?_, ?_⟩
  · have h1 : coSchlafliGraph.Adj (φ u) (φ (φ.symm (.lineL ⟨(0, 1), by decide⟩))) ∧
        coSchlafliGraph.Adj (φ v) (φ (φ.symm (.lineL ⟨(0, 1), by decide⟩))) := by
      rw [hu, hv, φ.apply_symm_apply]
      exact (hbase _).mpr rfl
    exact ⟨φ.map_rel_iff.mp h1.1, φ.map_rel_iff.mp h1.2⟩
  · intro w hw
    have hw' : coSchlafliGraph.Adj (.lineE 0) (φ w) ∧ coSchlafliGraph.Adj (.lineG 1) (φ w) := by
      rw [← hu, ← hv]
      exact ⟨φ.map_rel_iff.mpr hw.1, φ.map_rel_iff.mpr hw.2⟩
    have heq : φ w = .lineL ⟨(0, 1), by decide⟩ := (hbase (φ w)).mp hw'
    exact (φ.symm_apply_apply w).symm.trans (congrArg φ.symm heq)

/-- `coSchlafliGraph` is `K₄`-free (`CliqueFree 4`). -/
theorem cliqueFree_four_coSchlafliGraph : coSchlafliGraph.CliqueFree 4 := by
  by_contra hnot
  let f : completeGraph (Fin 4) ↪g coSchlafliGraph := topEmbeddingOfNotCliqueFree hnot
  have h01 : coSchlafliGraph.Adj (f 0) (f 1) := f.map_rel_iff.mpr (by decide)
  obtain ⟨w, _, huniq⟩ := existsUnique_common_neighbor_coSchlafliGraph h01
  have h2 : f 2 = w := huniq (f 2) ⟨f.map_rel_iff.mpr (by decide), f.map_rel_iff.mpr (by decide)⟩
  have h3 : f 3 = w := huniq (f 3) ⟨f.map_rel_iff.mpr (by decide), f.map_rel_iff.mpr (by decide)⟩
  have : (2 : Fin 4) = 3 := f.injective (h2.trans h3.symm)
  exact absurd this (by decide)

/-- The clique number of `coSchlafliGraph` is `3`. -/
theorem cliqueNum_coSchlafliGraph : coSchlafliGraph.cliqueNum = 3 := by
  apply le_antisymm
  · by_contra! hlt
    obtain ⟨s, hs⟩ := coSchlafliGraph.exists_isNClique_cliqueNum
    have hsub : ∃ t ⊆ s, t.card = 4 := Finset.exists_subset_card_eq (by rw [hs.card_eq]; omega)
    obtain ⟨t, hts, htc⟩ := hsub
    exact cliqueFree_four_coSchlafliGraph t ⟨hs.isClique.subset hts, htc⟩
  · let t : Finset CoSchlafliVert := {.lineE 0, .lineG 1, .lineL ⟨(0, 1), by decide⟩}
    have ht_card : t.card = 3 := by decide
    have ht_cl : coSchlafliGraph.IsClique (t : Set CoSchlafliVert) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe] at hx hy
      fin_cases hx <;> fin_cases hy <;> first | exact absurd rfl hxy | decide
    rw [← ht_card]
    exact ht_cl.card_le_cliqueNum

/-- `coSchlafliGraph` is `gemGraph`-free. -/
theorem isInducedSubgraphFree_gem_coSchlafliGraph :
    coSchlafliGraph.IsInducedSubgraphFree gemGraph := by
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun f ↦ ?_⟩
  have hadj : coSchlafliGraph.Adj (f (.inl 0)) (f (.inr 0)) := f.map_rel_iff.mpr (by decide)
  obtain ⟨w, _, huniq⟩ := existsUnique_common_neighbor_coSchlafliGraph hadj
  have h2 : f (.inr 2) = w :=
    huniq (f (.inr 2)) ⟨f.map_rel_iff.mpr (by decide), f.map_rel_iff.mpr (by decide)⟩
  have h3 : f (.inr 3) = w :=
    huniq (f (.inr 3)) ⟨f.map_rel_iff.mpr (by decide), f.map_rel_iff.mpr (by decide)⟩
  have : (Sum.inr 2 : Fin 1 ⊕ Fin 4) = .inr 3 := f.injective (h2.trans h3.symm)
  exact absurd this (by decide)

private def baseNonNbrVec : Fin 8 → CoSchlafliVert
  | 0 => .lineE 1
  | 1 => .lineG 0
  | 2 => .lineL ⟨(2, 3), by decide⟩
  | 3 => .lineL ⟨(4, 5), by decide⟩
  | 4 => .lineL ⟨(2, 4), by decide⟩
  | 5 => .lineL ⟨(3, 5), by decide⟩
  | 6 => .lineL ⟨(2, 5), by decide⟩
  | 7 => .lineL ⟨(3, 4), by decide⟩

private lemma exists_baseNonNbrVec_of_not_adj {x : CoSchlafliVert}
    (h0 : ¬ coSchlafliGraph.Adj (.lineE 0) x) (h1 : ¬ coSchlafliGraph.Adj (.lineG 1) x) :
    ∃ i : Fin 8, baseNonNbrVec i = x := by
  revert x h0 h1
  decide

private lemma baseNonNbrVec_unique_adj :
    ∀ i j k : Fin 8, coSchlafliGraph.Adj (baseNonNbrVec i) (baseNonNbrVec j) →
      coSchlafliGraph.Adj (baseNonNbrVec i) (baseNonNbrVec k) → j = k := by
  intro i j k hij hik
  have hmate : ∀ a b : Fin 8, coSchlafliGraph.Adj (baseNonNbrVec a) (baseNonNbrVec b) →
      b = ⟨a.val ^^^ 1, by fin_cases a <;> decide⟩ := by decide
  exact (hmate i j hij).trans (hmate i k hik).symm

/-- `coSchlafliGraph` is `(P₂ + P₃)`-free: every edge maps to `(.lineE 0, .lineG 1)`, whose 8 common
non-neighbors induce `4 K₂` and hence contain no `P₃`. -/
theorem isInducedSubgraphFree_p2PlusP3_coSchlafliGraph :
    coSchlafliGraph.IsInducedSubgraphFree p2PlusP3Graph := by
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun f ↦ ?_⟩
  have hu01 : coSchlafliGraph.Adj (f (.inl 0)) (f (.inl 1)) := f.map_rel_iff.mpr (by decide)
  obtain ⟨φ, hφ0, hφ1⟩ := exists_aut_apply_edge hu01
  let g : p2PlusP3Graph ↪g coSchlafliGraph := φ.toEmbedding.comp f
  have hg0 : g (.inl 0) = .lineE 0 := hφ0
  have hg1 : g (.inl 1) = .lineG 1 := hφ1
  have nonNbr : ∀ t : Fin 3, ¬ coSchlafliGraph.Adj (.lineE 0) (g (.inr t)) ∧
      ¬ coSchlafliGraph.Adj (.lineG 1) (g (.inr t)) := fun t ↦ by
    rw [← hg0, ← hg1]
    exact ⟨mt g.map_rel_iff.mp (by simp), mt g.map_rel_iff.mp (by simp)⟩
  obtain ⟨i₀, hi₀⟩ := exists_baseNonNbrVec_of_not_adj (nonNbr 0).1 (nonNbr 0).2
  obtain ⟨i₁, hi₁⟩ := exists_baseNonNbrVec_of_not_adj (nonNbr 1).1 (nonNbr 1).2
  obtain ⟨i₂, hi₂⟩ := exists_baseNonNbrVec_of_not_adj (nonNbr 2).1 (nonNbr 2).2
  have hadj10 : coSchlafliGraph.Adj (baseNonNbrVec i₁) (baseNonNbrVec i₀) := by
    rw [hi₁, hi₀]; exact g.map_rel_iff.mpr (by decide)
  have hadj12 : coSchlafliGraph.Adj (baseNonNbrVec i₁) (baseNonNbrVec i₂) := by
    rw [hi₁, hi₂]; exact g.map_rel_iff.mpr (by decide)
  have heq : i₀ = i₂ := baseNonNbrVec_unique_adj i₁ i₀ i₂ hadj10 hadj12
  have hg02 : g (.inr 0) = g (.inr 2) := by rw [← hi₀, ← hi₂, heq]
  exact absurd (g.injective hg02) (by decide)

/-- `coSchlafliGraph` is `(P₂ + P₃, gem)`-free. -/
theorem isP2P3GemFree_coSchlafliGraph : IsP2P3GemFree coSchlafliGraph :=
  ⟨isInducedSubgraphFree_p2PlusP3_coSchlafliGraph, isInducedSubgraphFree_gem_coSchlafliGraph⟩

/-! ### 4. Chromatic Number `χ(coSchlafliGraph) = 6 = optChiBound 3` -/

/-- Explicit proper `6`-coloring of `coSchlafliGraph`. -/
def coSchlafliSixColoring : coSchlafliGraph.Coloring (Fin 6) :=
  Coloring.mk
    (fun
      | .lineE _ => 0
      | .lineG _ => 1
      | .lineL p =>
          if p.1.1 = 0 then 2
          else if p.1.1 = 1 then 3
          else if p.1.1 = 2 then 4
          else 5)
    (fun {u v} hadj heq ↦ by
      rw [coSchlafliGraph_adj] at hadj
      cases u with
      | lineE i =>
        cases v with
        | lineE j => exact False.elim hadj
        | lineG j => revert i j hadj heq; decide
        | lineL q => revert i q hadj heq; decide
      | lineG i =>
        cases v with
        | lineE j => revert i j hadj heq; decide
        | lineG j => exact False.elim hadj
        | lineL q => revert i q hadj heq; decide
      | lineL p =>
        cases v with
        | lineE j => revert p j hadj heq; decide
        | lineG j => revert p j hadj heq; decide
        | lineL q => revert p q hadj heq; decide)

/-- `coSchlafliGraph` is `6`-colorable. -/
theorem colorable_six_coSchlafliGraph : coSchlafliGraph.Colorable 6 :=
  ⟨coSchlafliSixColoring⟩

private def inPairSet (F : Finset PairSix) (i j : Fin 6) : Prop :=
  ∃ h : i ≠ j, mkPair i j h ∈ F

private instance instDecidableInPairSet (F : Finset PairSix) (i j : Fin 6) :
    Decidable (inPairSet F i j) :=
  if h : i ≠ j then decidable_of_iff (mkPair i j h ∈ F)
    ⟨fun hm ↦ ⟨h, hm⟩, fun ⟨_, hm⟩ ↦ hm⟩
  else isFalse fun ⟨h', _⟩ ↦ h h'

private def otherOfMem (c : Fin 6) (p : PairSix) : Fin 6 :=
  if p.1.1 = c then p.1.2 else p.1.1

private lemma memPair_otherOfMem {c : Fin 6} {p : PairSix} (hc : memPair c p) :
    memPair (otherOfMem c p) p ∧ otherOfMem c p ≠ c := by
  dsimp [otherOfMem]
  split_ifs with h1
  · exact ⟨Or.inr rfl, h1 ▸ p.2.ne.symm⟩
  · have h2 : p.1.2 = c := hc.elim (fun h1' ↦ absurd h1'.symm h1) Eq.symm
    exact ⟨Or.inl rfl, h2 ▸ p.2.ne⟩

private lemma otherOfMem_mem_of_supp {U : Finset (Fin 6)} {c : Fin 6} {p : PairSix}
    (hpU : p.1.1 ∈ U ∧ p.1.2 ∈ U) : otherOfMem c p ∈ U := by
  dsimp [otherOfMem]; split_ifs <;> [exact hpU.2; exact hpU.1]

private lemma otherOfMem_mkPair {c x : Fin 6} (hcx : c ≠ x) :
    otherOfMem c (mkPair c x hcx) = x := by
  dsimp [otherOfMem]
  split_ifs with h1
  · rcases (memPair_mkPair hcx).mpr (Or.inr rfl) with hxc | hxq2
    · exact absurd (hxc.trans h1).symm hcx
    · exact hxq2.symm
  · have h2 : (mkPair c x hcx).1.2 = c := by
      rcases (memPair_mkPair hcx).mpr (Or.inl rfl) with hc1 | hc2
      · exact absurd hc1.symm h1
      · exact hc2.symm
    rcases (memPair_mkPair hcx).mpr (Or.inr rfl) with hxq1 | hxq2
    · exact hxq1.symm
    · exact absurd (hxq2.trans h2).symm hcx

private lemma card_pair_branch {F : Finset PairSix} {U : Finset (Fin 6)}
    (hSupp : ∀ p ∈ F, p.1.1 ∈ U ∧ p.1.2 ∈ U)
    {p₀ : PairSix} {c d : Fin 6} (hcd : c ≠ d) (hd_p₀ : memPair d p₀)
    (hno_both : ∀ q : PairSix, memPair c q → memPair d q → q = p₀) :
    ((F.erase p₀).filter (fun q ↦ memPair c q)).card =
      (((U.erase c).erase d).filter (fun x ↦ inPairSet F c x)).card := by
  refine Finset.card_bij (fun q _ ↦ otherOfMem c q) ?_ ?_ ?_
  · intro q hq
    obtain ⟨hqe, hcq⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqne, hqF⟩ := Finset.mem_erase.mp hqe
    obtain ⟨hm, hnec⟩ := memPair_otherOfMem hcq
    have hned : otherOfMem c q ≠ d := fun hxd ↦ hqne (hno_both q hcq (hxd ▸ hm))
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
      ⟨hned, Finset.mem_erase.mpr ⟨hnec, otherOfMem_mem_of_supp (hSupp q hqF)⟩⟩, hnec.symm, ?_⟩
    rw [mkPair_eq_of_mem hnec.symm hcq hm]
    exact hqF
  · intro q₁ hq₁ q₂ hq₂ heq
    have hc1 := (Finset.mem_filter.mp hq₁).2
    have hc2 := (Finset.mem_filter.mp hq₂).2
    obtain ⟨hm1, hne1⟩ := memPair_otherOfMem hc1
    obtain ⟨hm2, _⟩ := memPair_otherOfMem hc2
    exact (mkPair_eq_of_mem hne1.symm hc1 hm1).symm.trans
      (mkPair_eq_of_mem hne1.symm hc2 (heq.symm ▸ hm2))
  · intro x hx
    obtain ⟨hxR, hcx, hmkF⟩ := Finset.mem_filter.mp hx
    have hxd : x ≠ d := (Finset.mem_erase.mp hxR).1
    let q := mkPair c x hcx
    have hqp₀ : q ≠ p₀ := fun h ↦ by
      rcases (memPair_mkPair hcx).mp (h.symm ▸ hd_p₀) with hdc | hdx
      · exact hcd hdc.symm
      · exact hxd hdx.symm
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hqp₀, hmkF⟩,
      (memPair_mkPair hcx).mpr (Or.inl rfl)⟩, otherOfMem_mkPair hcx⟩

/-- Erdős–Ko–Rado decomposition for pairwise-intersecting families of `2`-subsets supported on
`U ⊆ Fin 6`: given `p₀ ∈ F`, `F \ {p₀}` splits into `a`-neighbors `A` and `b`-neighbors `B` inside
`U \ {a, b}` satisfying `∀ x ∈ A, ∀ y ∈ B, x = y`. -/
private lemma intersecting_pairs_decomp {F : Finset PairSix} {U : Finset (Fin 6)}
    (hInt : ∀ p ∈ F, ∀ q ∈ F, ¬ coSchlafliAdj (.lineL p) (.lineL q))
    (hSupp : ∀ p ∈ F, p.1.1 ∈ U ∧ p.1.2 ∈ U) {p₀ : PairSix} (hp₀ : p₀ ∈ F) :
    let a := p₀.1.1
    let b := p₀.1.2
    let R := (U.erase a).erase b
    let A := R.filter (fun x ↦ inPairSet F a x)
    let B := R.filter (fun y ↦ inPairSet F b y)
    R.card + 2 = U.card ∧ F.card = 1 + A.card + B.card ∧ (∀ x ∈ A, ∀ y ∈ B, x = y) := by
  intro a b R A B
  have hab : a ≠ b := p₀.2.ne
  have hR_card : R.card + 2 = U.card := by
    have h1 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hab.symm, (hSupp p₀ hp₀).2⟩)
    have h2 := Finset.card_erase_add_one (hSupp p₀ hp₀).1
    exact (congrArg (· + 1) h1).trans (by omega)
  have hno_both : ∀ q : PairSix, memPair a q → memPair b q → q = p₀ := fun q haq hbq ↦
    (mkPair_eq_of_mem hab haq hbq).symm.trans (mkPair_eq_of_mem hab (Or.inl rfl) (Or.inr rfl))
  have hmeet : ∀ q ∈ F, memPair a q ∨ memPair b q := fun q hq ↦ by
    have hn := hInt p₀ hp₀ q hq
    rw [lineL_adj_iff_not_exists_memPair] at hn
    push Not at hn
    obtain ⟨k, hkp₀, hkq⟩ := hn
    exact hkp₀.elim (fun e ↦ Or.inl (hkq.imp (e.symm.trans ·) (e.symm.trans ·)))
      (fun e ↦ Or.inr (hkq.imp (e.symm.trans ·) (e.symm.trans ·)))
  let Fa := (F.erase p₀).filter (fun q ↦ memPair a q)
  let Fb := (F.erase p₀).filter (fun q ↦ memPair b q)
  have hdisj : Disjoint Fa Fb := Finset.disjoint_left.mpr fun q hqa hqb ↦
    (Finset.mem_erase.mp (Finset.mem_filter.mp hqa).1).1
      (hno_both q (Finset.mem_filter.mp hqa).2 (Finset.mem_filter.mp hqb).2)
  have hunion : Fa ∪ Fb = F.erase p₀ := by
    ext q
    simp only [Fa, Fb, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun h ↦ h.elim And.left And.left, fun ⟨hne, hqF⟩ ↦
      (hmeet q hqF).imp (fun haq ↦ ⟨⟨hne, hqF⟩, haq⟩) (fun hbq ↦ ⟨⟨hne, hqF⟩, hbq⟩)⟩
  have hFa_card : Fa.card = A.card := card_pair_branch hSupp hab (Or.inr rfl) hno_both
  have hFb_card : Fb.card = B.card := by
    simpa only [R, B, Finset.erase_right_comm] using
      card_pair_branch hSupp hab.symm (Or.inl rfl) (fun q hbq haq ↦ hno_both q haq hbq)
  have hF_card : F.card = 1 + A.card + B.card := by
    have her := Finset.card_erase_add_one hp₀
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hFa_card, hFb_card] at her
    omega
  refine ⟨hR_card, hF_card, fun x hx y hy ↦ ?_⟩
  obtain ⟨hxR, hax, hxF⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyR, hby, hyF⟩ := Finset.mem_filter.mp hy
  have hxb : x ≠ b := (Finset.mem_erase.mp hxR).1
  have hya : y ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hyR).2).1
  have hn := hInt (mkPair a x hax) hxF (mkPair b y hby) hyF
  rw [lineL_adj_iff_not_exists_memPair] at hn
  push Not at hn
  obtain ⟨k, hkx, hky⟩ := hn
  rw [memPair_mkPair] at hkx hky
  rcases hkx with rfl | rfl <;> rcases hky with h | h
  · exact absurd h hab
  · exact absurd h.symm hya
  · exact absurd h hxb
  · exact h

private lemma card_star_on_set {U : Finset (Fin 6)} {c : Fin 6} (hcU : c ∈ U) :
    (Finset.univ.filter (fun p : PairSix ↦ memPair c p ∧ p.1.1 ∈ U ∧ p.1.2 ∈ U)).card =
      U.card - 1 := by
  rw [← Finset.card_erase_of_mem hcU]
  refine Finset.card_bij (fun p _ ↦ otherOfMem c p) ?_ ?_ ?_
  · intro p hp
    obtain ⟨_, hcp, hpU⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_erase.mpr ⟨(memPair_otherOfMem hcp).2, otherOfMem_mem_of_supp hpU⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    have hc1 := (Finset.mem_filter.mp hp₁).2.1
    have hc2 := (Finset.mem_filter.mp hp₂).2.1
    obtain ⟨hm1, hne1⟩ := memPair_otherOfMem hc1
    obtain ⟨hm2, _⟩ := memPair_otherOfMem hc2
    exact (mkPair_eq_of_mem hne1.symm hc1 hm1).symm.trans
      (mkPair_eq_of_mem hne1.symm hc2 (heq.symm ▸ hm2))
  · intro x hx
    obtain ⟨hxc, hxU⟩ := Finset.mem_erase.mp hx
    let p := mkPair c x hxc.symm
    have hm1 : memPair p.1.1 p := Or.inl rfl
    have hm2 : memPair p.1.2 p := Or.inr rfl
    rw [memPair_mkPair] at hm1 hm2
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (memPair_mkPair hxc.symm).mpr (Or.inl rfl),
      hm1.elim (· ▸ hcU) (· ▸ hxU), hm2.elim (· ▸ hcU) (· ▸ hxU)⟩, otherOfMem_mkPair hxc.symm⟩

private lemma subset_star_of_branch_empty {F : Finset PairSix} {U : Finset (Fin 6)}
    (hSupp : ∀ p ∈ F, p.1.1 ∈ U ∧ p.1.2 ∈ U) {c d : Fin 6}
    (hmeet : ∀ q ∈ F, memPair c q ∨ memPair d q)
    (hEmpty : ((U.erase d).erase c).filter (fun x ↦ inPairSet F d x) = ∅) :
    F ⊆ Finset.univ.filter (fun p : PairSix ↦ memPair c p ∧ p.1.1 ∈ U ∧ p.1.2 ∈ U) := by
  intro q hq
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ q, ?_, hSupp q hq⟩
  by_contra hnc
  have hqd : memPair d q := (hmeet q hq).resolve_left hnc
  obtain ⟨hm, hne_d⟩ := memPair_otherOfMem hqd
  have hne_c : otherOfMem d q ≠ c := fun hxc ↦ hnc (hxc ▸ hm)
  have hx_mem : otherOfMem d q ∈ ((U.erase d).erase c).filter (fun x ↦ inPairSet F d x) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne_c,
      Finset.mem_erase.mpr ⟨hne_d, otherOfMem_mem_of_supp (hSupp q hq)⟩⟩, hne_d.symm, ?_⟩
    rw [mkPair_eq_of_mem hne_d.symm hqd hm]
    exact hq
  rw [hEmpty] at hx_mem
  exact Finset.notMem_empty _ hx_mem

/-- Upper bounds on a pairwise-intersecting family `F : Finset PairSix` supported on
`U : Finset (Fin 6)`, plus equality characterizations at `(U.card = 3, F.card = 3)` and
`(U.card ≥ 5, F.card = U.card - 1)`. -/
private lemma intersecting_pairs_bounds {F : Finset PairSix} {U : Finset (Fin 6)}
    (hInt : ∀ p ∈ F, ∀ q ∈ F, ¬ coSchlafliAdj (.lineL p) (.lineL q))
    (hSupp : ∀ p ∈ F, p.1.1 ∈ U ∧ p.1.2 ∈ U) :
    (U.card ≤ 1 → F.card = 0) ∧
    (U.card = 2 → F.card ≤ 1) ∧
    (U.card = 3 → F.card ≤ 3 ∧
      (F.card = 3 → F = Finset.univ.filter (fun p : PairSix ↦ p.1.1 ∈ U ∧ p.1.2 ∈ U))) ∧
    (U.card = 4 → F.card ≤ 3) ∧
    (5 ≤ U.card → F.card ≤ U.card - 1 ∧
      (F.card = U.card - 1 → ∃ c ∈ U,
        F = Finset.univ.filter (fun p : PairSix ↦ memPair c p ∧ p.1.1 ∈ U ∧ p.1.2 ∈ U))) := by
  by_cases hne : F.Nonempty
  · obtain ⟨p₀, hp₀⟩ := hne
    obtain ⟨hR_card, hF_card, hAB_eq⟩ := intersecting_pairs_decomp hInt hSupp hp₀
    set a := p₀.1.1
    set b := p₀.1.2
    set R := (U.erase a).erase b
    set A := R.filter (fun x ↦ inPairSet F a x)
    set B := R.filter (fun y ↦ inPairSet F b y)
    have hA_le : A.card ≤ R.card := Finset.card_filter_le _ _
    have hB_le : B.card ≤ R.card := Finset.card_filter_le _ _
    have hAB_bound : A.Nonempty → B.Nonempty → A.card ≤ 1 ∧ B.card ≤ 1 := by
      rintro ⟨x₀, hx₀⟩ ⟨y₀, hy₀⟩
      exact ⟨Finset.card_le_one.mpr fun x₁ hx₁ x₂ hx₂ ↦
          (hAB_eq x₁ hx₁ y₀ hy₀).trans (hAB_eq x₂ hx₂ y₀ hy₀).symm,
        Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ ↦
          (hAB_eq x₀ hx₀ y₁ hy₁).symm.trans (hAB_eq x₀ hx₀ y₂ hy₂)⟩
    have hcard_general : F.card ≤ max (U.card - 1) 3 := by
      by_cases hA : A.Nonempty
      · by_cases hB : B.Nonempty
        · obtain ⟨h1, h2⟩ := hAB_bound hA hB; omega
        · rw [Finset.not_nonempty_iff_eq_empty.mp hB, Finset.card_empty] at hF_card; omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hA, Finset.card_empty] at hF_card; omega
    refine ⟨fun h1 ↦ by omega, fun h2 ↦ by omega, fun h3 ↦ ⟨by omega, fun hF3 ↦ ?_⟩,
      fun h4 ↦ by omega, fun h5 ↦ ⟨by omega, fun hFeq ↦ ?_⟩⟩
    · let Fall := Finset.univ.filter (fun p : PairSix ↦ p.1.1 ∈ U ∧ p.1.2 ∈ U)
      have hsub : F ⊆ Fall := fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ p, hSupp p hp⟩
      obtain ⟨c, hcR⟩ := Finset.card_eq_one.mp (by omega : R.card = 1)
      have hc_in_R : c ∈ R := hcR ▸ Finset.mem_singleton_self c
      have hU_eq : U = {a, b, c} := by
        ext x
        have hxR : x ∈ R ↔ x = c := by rw [hcR, Finset.mem_singleton]
        simp only [R, Finset.mem_erase] at hxR
        simp only [Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun hxU ↦ ?_, fun h ↦ ?_⟩
        · by_cases hxa : x = a
          · exact Or.inl hxa
          · by_cases hxb : x = b
            · exact Or.inr (Or.inl hxb)
            · exact Or.inr (Or.inr (hxR.mp ⟨hxb, hxa, hxU⟩))
        · rcases h with hxa | hxb | hxc
          · exact hxa ▸ (hSupp p₀ hp₀).1
          · exact hxb ▸ (hSupp p₀ hp₀).2
          · exact hxc ▸ (Finset.mem_erase.mp (Finset.mem_erase.mp hc_in_R).2).2
      have hFall_le : Fall.card ≤ 3 := by
        have hc_ne_b : c ≠ b := (Finset.mem_erase.mp hc_in_R).1
        have hc_ne_a : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc_in_R).2).1
        let threePairs : Finset PairSix :=
          {mkPair a b p₀.2.ne, mkPair a c hc_ne_a.symm, mkPair b c hc_ne_b.symm}
        have hFall_sub : Fall ⊆ threePairs := by
          intro q hq
          obtain ⟨_, hq1, hq2⟩ := Finset.mem_filter.mp hq
          rw [hU_eq] at hq1 hq2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq1 hq2
          simp only [threePairs, Finset.mem_insert, Finset.mem_singleton]
          rcases hq1 with h1 | h1 | h1 <;> rcases hq2 with h2 | h2 | h2
          · exact absurd (h1.trans h2.symm) q.2.ne
          · exact Or.inl (mkPair_eq_of_mem p₀.2.ne (Or.inl h1.symm) (Or.inr h2.symm)).symm
          · exact Or.inr (Or.inl
              (mkPair_eq_of_mem hc_ne_a.symm (Or.inl h1.symm) (Or.inr h2.symm)).symm)
          · exact Or.inl (mkPair_eq_of_mem p₀.2.ne (Or.inr h2.symm) (Or.inl h1.symm)).symm
          · exact absurd (h1.trans h2.symm) q.2.ne
          · exact Or.inr (Or.inr
              (mkPair_eq_of_mem hc_ne_b.symm (Or.inl h1.symm) (Or.inr h2.symm)).symm)
          · exact Or.inr (Or.inl
              (mkPair_eq_of_mem hc_ne_a.symm (Or.inr h2.symm) (Or.inl h1.symm)).symm)
          · exact Or.inr (Or.inr
              (mkPair_eq_of_mem hc_ne_b.symm (Or.inr h2.symm) (Or.inl h1.symm)).symm)
          · exact absurd (h1.trans h2.symm) q.2.ne
        exact (Finset.card_le_card hFall_sub).trans
          ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
            ((Finset.card_insert_le _ _).trans (by simp)) 1))
      exact Finset.eq_of_subset_of_card_le hsub (by rw [hF3]; exact hFall_le)
    · have hnot_both : ¬ (A.Nonempty ∧ B.Nonempty) := fun ⟨hA, hB⟩ ↦ by
        obtain ⟨h1, h2⟩ := hAB_bound hA hB; omega
      have hmeet : ∀ q ∈ F, memPair a q ∨ memPair b q := fun q hq ↦ by
        have hn := hInt p₀ hp₀ q hq
        rw [lineL_adj_iff_not_exists_memPair] at hn
        push Not at hn
        obtain ⟨k, hkp₀, hkq⟩ := hn
        exact hkp₀.elim (fun e ↦ Or.inl (hkq.imp (e.symm.trans ·) (e.symm.trans ·)))
          (fun e ↦ Or.inr (hkq.imp (e.symm.trans ·) (e.symm.trans ·)))
      by_cases hB : B.Nonempty
      · have hA0 : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp (fun hA ↦ hnot_both ⟨hA, hB⟩)
        refine ⟨b, (hSupp p₀ hp₀).2, Finset.eq_of_subset_of_card_le
          (subset_star_of_branch_empty hSupp (fun q hq ↦ (hmeet q hq).symm) hA0) ?_⟩
        rw [card_star_on_set (hSupp p₀ hp₀).2, hFeq]
      · have hB0 : ((U.erase b).erase a).filter (fun y ↦ inPairSet F b y) = ∅ := by
          simpa only [R, B, Finset.erase_right_comm] using Finset.not_nonempty_iff_eq_empty.mp hB
        refine ⟨a, (hSupp p₀ hp₀).1, Finset.eq_of_subset_of_card_le
          (subset_star_of_branch_empty hSupp hmeet hB0) ?_⟩
        rw [card_star_on_set (hSupp p₀ hp₀).1, hFeq]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact ⟨fun _ ↦ rfl, fun _ ↦ Nat.zero_le _, fun _ ↦ ⟨Nat.zero_le _, fun h ↦ by omega⟩,
      fun _ ↦ Nat.zero_le _, fun _ ↦ ⟨Nat.zero_le _, fun h ↦ by omega⟩⟩

private def lineEFinset : Finset CoSchlafliVert := Finset.univ.image CoSchlafliVert.lineE
private def lineGFinset : Finset CoSchlafliVert := Finset.univ.image CoSchlafliVert.lineG

private lemma card_lineEFinset : lineEFinset.card = 6 := by
  rw [lineEFinset, Finset.card_image_of_injective _ (fun _ _ h ↦ by injection h),
    Finset.card_univ, Fintype.card_fin]

/-- Classification of independent sets `I` of `coSchlafliGraph` disjoint from `E`:
`I.card ≤ 6`, and if `I.card = 6` then `I = G` or `I = {G_i | i ∈ A} ∪ {L_p | p ⊆ Aᶜ}` with
`A.card = 3`. -/
private lemma indep_disjoint_lineE {I : Finset CoSchlafliVert}
    (hInd : coSchlafliGraph.IsIndepSet (I : Set CoSchlafliVert))
    (hnoE : ∀ i : Fin 6, .lineE i ∉ I) :
    I.card ≤ 6 ∧
      (I.card = 6 →
        I = lineGFinset ∨
          ∃ A : Finset (Fin 6), A.card = 3 ∧
            I = A.image CoSchlafliVert.lineG ∪
              (Finset.univ.filter (fun p : PairSix ↦ p.1.1 ∉ A ∧ p.1.2 ∉ A)).image
                CoSchlafliVert.lineL) := by
  let IG : Finset (Fin 6) := Finset.univ.filter (fun i ↦ .lineG i ∈ I)
  let IL : Finset PairSix := Finset.univ.filter (fun p ↦ .lineL p ∈ I)
  have hI_eq : I = IG.image CoSchlafliVert.lineG ∪ IL.image CoSchlafliVert.lineL := by
    ext x; cases x with
    | lineE i => simp [IG, IL, hnoE i]
    | lineG i => simp [IG, IL]
    | lineL p => simp [IG, IL]
  have hdisj : Disjoint (IG.image CoSchlafliVert.lineG) (IL.image CoSchlafliVert.lineL) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp hx2
    cases h
  have hI_card : I.card = IG.card + IL.card := by
    rw [hI_eq, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ h ↦ by injection h),
      Finset.card_image_of_injective _ (fun _ _ h ↦ by injection h)]
  let U : Finset (Fin 6) := IGᶜ
  have hU_card : U.card + IG.card = 6 := Finset.card_compl_add_card IG
  have hInt : ∀ p ∈ IL, ∀ q ∈ IL, ¬ coSchlafliAdj (.lineL p) (.lineL q) := fun p hp q hq hadj ↦
    hInd (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
      (fun h ↦ coSchlafliAdj_irrefl (.lineL p) (h ▸ hadj)) ((coSchlafliGraph_adj _ _).mpr hadj)
  have hSupp : ∀ p ∈ IL, p.1.1 ∈ U ∧ p.1.2 ∈ U := by
    intro p hp
    have hpI : .lineL p ∈ I := (Finset.mem_filter.mp hp).2
    simp only [U, Finset.mem_compl, IG, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h1 ↦ hInd h1 hpI (fun h ↦ by cases h) ((coSchlafliGraph_adj _ _).mpr (Or.inl rfl)),
      fun h2 ↦ hInd h2 hpI (fun h ↦ by cases h) ((coSchlafliGraph_adj _ _).mpr (Or.inr rfl))⟩
  obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := intersecting_pairs_bounds hInt hSupp
  have hIG_le : IG.card ≤ 6 := by simpa using Finset.card_le_univ IG
  have hnot6 : IG.card ≠ 3 → IG.card ≠ 6 → I.card ≤ 5 := by
    intro hne3 hne6
    rcases (by omega : IG.card = 0 ∨ IG.card = 1 ∨ IG.card = 2 ∨ IG.card = 4 ∨ IG.card = 5) with
      h | h | h | h | h
    · have := (hb5 (by omega)).1; omega
    · have := (hb5 (by omega)).1; omega
    · have := hb4 (by omega); omega
    · have := hb2 (by omega); omega
    · have := hb1 (by omega); omega
  refine ⟨?_, fun h6 ↦ ?_⟩
  · by_cases h3 : IG.card = 3
    · have := (hb3 (by omega)).1; omega
    · by_cases h6' : IG.card = 6
      · have := hb1 (by omega); omega
      · have := hnot6 h3 h6'; omega
  · by_cases h3 : IG.card = 3
    · right
      have hIL_eq := (hb3 (by omega)).2 (by omega)
      exact ⟨IG, h3, by rw [hI_eq, hIL_eq]; simp [U]⟩
    · by_cases h6' : IG.card = 6
      · left
        have hIL0 : IL = ∅ := Finset.card_eq_zero.mp (hb1 (by omega))
        have hIG_univ : IG = Finset.univ :=
          Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [h6'])
        rw [hI_eq, hIG_univ, hIL0, Finset.image_empty, Finset.union_empty]; rfl
      · have := hnot6 h3 h6'; omega

private lemma exists_perm_map_three_set {A : Finset (Fin 6)} (hA : A.card = 3) :
    let B : Finset (Fin 6) := {3, 4, 5}
    ∃ σ : Equiv.Perm (Fin 6), ∀ x : Fin 6, σ x ∈ B ↔ x ∈ A := by
  intro B
  have hB : B.card = 3 := by decide
  let e₁ : { x : Fin 6 // x ∈ A } ≃ { x : Fin 6 // x ∈ B } :=
    Fintype.equivOfCardEq (by simp [Fintype.card_coe, hA, hB])
  let e₂ : { x : Fin 6 // x ∉ A } ≃ { x : Fin 6 // x ∉ B } :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe,
        Fintype.card_coe, hA, hB])
  let σ : Equiv.Perm (Fin 6) :=
    (Equiv.sumCompl (· ∈ A)).symm.trans ((e₁.sumCongr e₂).trans (Equiv.sumCompl (· ∈ B)))
  refine ⟨σ, fun x ↦ ?_⟩
  by_cases hx : x ∈ A
  · have hval : σ x = (e₁ ⟨x, hx⟩).1 := by simp [σ, Equiv.sumCompl_symm_apply_of_pos hx]
    rw [hval]; exact ⟨fun _ ↦ hx, fun _ ↦ (e₁ ⟨x, hx⟩).2⟩
  · have hval : σ x = (e₂ ⟨x, hx⟩).1 := by simp [σ, Equiv.sumCompl_symm_apply_of_neg hx]
    rw [hval]; exact ⟨fun hB' ↦ absurd hB' (e₂ ⟨x, hx⟩).2, fun hA' ↦ absurd hA' hx⟩

private lemma mkPair_notMem_of_iff {A B : Finset (Fin 6)} {σ : Equiv.Perm (Fin 6)}
    (hσ : ∀ x : Fin 6, σ x ∈ B ↔ x ∈ A) {p : PairSix} (hp1 : p.1.1 ∉ A) (hp2 : p.1.2 ∉ A) :
    (mkPair (σ p.1.1) (σ p.1.2) (σ.injective.ne p.2.ne)).1.1 ∉ B ∧
      (mkPair (σ p.1.1) (σ p.1.2) (σ.injective.ne p.2.ne)).1.2 ∉ B := by
  let q := mkPair (σ p.1.1) (σ p.1.2) (σ.injective.ne p.2.ne)
  have hm1 : memPair q.1.1 q := Or.inl rfl
  have hm2 : memPair q.1.2 q := Or.inr rfl
  rw [memPair_mkPair] at hm1 hm2
  refine ⟨fun hB ↦ ?_, fun hB ↦ ?_⟩
  · rcases hm1 with e | e
    · rw [e] at hB; exact hp1 ((hσ p.1.1).mp hB)
    · rw [e] at hB; exact hp2 ((hσ p.1.2).mp hB)
  · rcases hm2 with e | e
    · rw [e] at hB; exact hp1 ((hσ p.1.1).mp hB)
    · rw [e] at hB; exact hp2 ((hσ p.1.2).mp hB)

private lemma aut_of_disjoint_lineE_six {J : Finset CoSchlafliVert}
    (hInd : coSchlafliGraph.IsIndepSet (J : Set CoSchlafliVert))
    (hnoE : ∀ i : Fin 6, .lineE i ∉ J) (hJ6 : J.card = 6) :
    ∃ ψ : coSchlafliGraph ≃g coSchlafliGraph, J.image ψ = lineEFinset := by
  rcases (indep_disjoint_lineE hInd hnoE).2 hJ6 with hG_all | ⟨A, hA3, hJA⟩
  · refine ⟨swapEG, Finset.eq_of_subset_of_card_le ?_ ?_⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rw [hG_all] at hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    · rw [card_lineEFinset, Finset.card_image_of_injective _ swapEG.injective, hJ6]
  · obtain ⟨τ, hτ⟩ := exists_perm_map_three_set hA3
    let ψ := (permSymm τ).trans (cremonaTopThree.trans swapEG)
    refine ⟨ψ, Finset.eq_of_subset_of_card_le ?_ ?_⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rw [hJA, Finset.mem_union] at hx
      rcases hx with hxG | hxL
      · obtain ⟨i, hiA, rfl⟩ := Finset.mem_image.mp hxG
        have hτi : τ i ∈ ({3, 4, 5} : Finset (Fin 6)) := (hτ i).mpr hiA
        change swapEG (cremonaTopThree (permSymm τ (.lineG i))) ∈ lineEFinset
        rw [permSymm_apply_lineG, cremonaTopThree_apply]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hτi
        rcases hτi with hk | hk | hk <;> rw [hk]
        · exact Finset.mem_image.mpr ⟨3, Finset.mem_univ 3, rfl⟩
        · exact Finset.mem_image.mpr ⟨4, Finset.mem_univ 4, rfl⟩
        · exact Finset.mem_image.mpr ⟨5, Finset.mem_univ 5, rfl⟩
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hxL
        obtain ⟨_, hp1, hp2⟩ := Finset.mem_filter.mp hp
        change swapEG (cremonaTopThree (permSymm τ (.lineL p))) ∈ lineEFinset
        rw [permSymm_apply_lineL, cremonaTopThree_apply]
        obtain ⟨hq1, hq2⟩ := mkPair_notMem_of_iff hτ hp1 hp2
        have hcrem : ∀ q' : PairSix, q'.1.1 ∉ ({3, 4, 5} : Finset (Fin 6)) →
            q'.1.2 ∉ ({3, 4, 5} : Finset (Fin 6)) →
            ∃ k : Fin 6, swapEG (cremonaTopThreeFun (.lineL q')) = .lineE k := by decide
        obtain ⟨k, hk⟩ := hcrem _ hq1 hq2
        exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk.symm⟩
    · rw [card_lineEFinset, Finset.card_image_of_injective _ ψ.injective, hJ6]

/-- Every independent finset `I` of `coSchlafliGraph` has `I.card ≤ 6`, and every `6`-element
independent finset maps onto `lineEFinset` under an explicit automorphism. -/
private lemma indep_card_le_six_and_aut {I : Finset CoSchlafliVert}
    (hInd : coSchlafliGraph.IsIndepSet (I : Set CoSchlafliVert)) :
    I.card ≤ 6 ∧
      (I.card = 6 → ∃ φ : coSchlafliGraph ≃g coSchlafliGraph, I.image φ = lineEFinset) := by
  let IE : Finset (Fin 6) := Finset.univ.filter (fun i ↦ .lineE i ∈ I)
  let IG : Finset (Fin 6) := Finset.univ.filter (fun i ↦ .lineG i ∈ I)
  by_cases hE : IE.Nonempty
  · by_cases hG : IG.Nonempty
    · obtain ⟨i₀, hi₀⟩ := hE
      obtain ⟨j₀, hj₀⟩ := hG
      have hi₀I : .lineE i₀ ∈ I := (Finset.mem_filter.mp hi₀).2
      have hj₀I : .lineG j₀ ∈ I := (Finset.mem_filter.mp hj₀).2
      have hij : i₀ = j₀ := by
        by_contra hne
        exact hInd hi₀I hj₀I (fun h ↦ by cases h) ((coSchlafliGraph_adj _ _).mpr hne)
      subst hij
      have hIE_eq : IE = {i₀} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hi₀, fun i hi ↦ by
        by_contra hne
        exact hInd (Finset.mem_filter.mp hi).2 hj₀I (fun h ↦ by cases h)
          ((coSchlafliGraph_adj _ _).mpr hne)⟩
      have hIG_eq : IG = {i₀} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hj₀, fun j hj ↦ by
        by_contra hne
        exact hInd hi₀I (Finset.mem_filter.mp hj).2 (fun h ↦ by cases h)
          ((coSchlafliGraph_adj _ _).mpr (Ne.symm hne))⟩
      let IL : Finset PairSix := Finset.univ.filter (fun p ↦ .lineL p ∈ I)
      have hI_eq : I = {.lineE i₀, .lineG i₀} ∪ IL.image CoSchlafliVert.lineL := by
        ext x; cases x with
        | lineE i =>
          have : .lineE i ∈ I ↔ i ∈ IE := by simp [IE]
          rw [this, hIE_eq]; simp
        | lineG i =>
          have : .lineG i ∈ I ↔ i ∈ IG := by simp [IG]
          rw [this, hIG_eq]; simp
        | lineL p => simp [IL]
      have hdisj : Disjoint ({.lineE i₀, .lineG i₀} : Finset CoSchlafliVert)
          (IL.image CoSchlafliVert.lineL) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx2
        simp at hx1
      have hI_card : I.card = 2 + IL.card := by
        rw [hI_eq, Finset.card_union_of_disjoint hdisj,
          Finset.card_pair (fun h ↦ by cases h),
          Finset.card_image_of_injective _ (fun _ _ h ↦ by injection h)]
      let U : Finset (Fin 6) := ({i₀} : Finset (Fin 6))ᶜ
      have hU_card : U.card = 5 := by
        have h := Finset.card_compl_add_card ({i₀} : Finset (Fin 6))
        have h1 : ({i₀} : Finset (Fin 6)).card = 1 := Finset.card_singleton i₀
        have h6 : Fintype.card (Fin 6) = 6 := Fintype.card_fin 6
        change U.card + ({i₀} : Finset (Fin 6)).card = Fintype.card (Fin 6) at h
        omega
      have hInt : ∀ p ∈ IL, ∀ q ∈ IL, ¬ coSchlafliAdj (.lineL p) (.lineL q) := fun p hp q hq ha ↦
        hInd (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
          (fun h ↦ coSchlafliAdj_irrefl (.lineL p) (h ▸ ha)) ((coSchlafliGraph_adj _ _).mpr ha)
      have hSupp : ∀ p ∈ IL, p.1.1 ∈ U ∧ p.1.2 ∈ U := by
        intro p hp
        have hpI := (Finset.mem_filter.mp hp).2
        simp only [U, Finset.mem_compl, Finset.mem_singleton]
        exact ⟨fun h1 ↦ hInd hi₀I hpI (fun h ↦ by cases h)
            ((coSchlafliGraph_adj _ _).mpr (Or.inl h1.symm)),
          fun h2 ↦ hInd hi₀I hpI (fun h ↦ by cases h)
            ((coSchlafliGraph_adj _ _).mpr (Or.inr h2.symm))⟩
      obtain ⟨_, _, _, _, hb5⟩ := intersecting_pairs_bounds hInt hSupp
      have hIL_le : IL.card ≤ 4 := by have := (hb5 (by omega)).1; omega
      refine ⟨by omega, fun h6 ↦ ?_⟩
      obtain ⟨c, hcU, hIL_eq⟩ := (hb5 (by omega)).2 (by omega)
      have hci₀ : c ≠ i₀ := by simpa [U] using hcU
      let σ₁ := Equiv.swap i₀ 3
      have hc3 : σ₁ c ≠ 3 := fun h ↦
        hci₀ (σ₁.injective (h.trans (Equiv.swap_apply_left i₀ 3).symm))
      let σ := σ₁.trans (Equiv.swap (σ₁ c) 0)
      have hσ_i₀ : σ i₀ = 3 := by
        change Equiv.swap (σ₁ c) 0 (σ₁ i₀) = 3
        rw [Equiv.swap_apply_left]
        exact Equiv.swap_apply_of_ne_of_ne hc3.symm (by decide)
      have hσ_c : σ c = 0 := Equiv.swap_apply_left (σ₁ c) 0
      let φ₀ := (permSymm σ).trans cremonaTopThree
      let J' := I.image φ₀
      have hJ'_noE : ∀ k : Fin 6, .lineE k ∉ J' := by
        intro k hk
        obtain ⟨x, hxI, hyk⟩ := Finset.mem_image.mp hk
        change cremonaTopThree (permSymm σ x) = .lineE k at hyk
        rw [hI_eq] at hxI
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_image] at hxI
        rcases hxI with (rfl | rfl) | ⟨p, hpIL, rfl⟩
        · rw [permSymm_apply_lineE, hσ_i₀, cremonaTopThree_apply] at hyk
          cases hyk
        · rw [permSymm_apply_lineG, hσ_i₀, cremonaTopThree_apply] at hyk
          cases hyk
        · rw [hIL_eq] at hpIL
          obtain ⟨_, hcp, _, _⟩ := Finset.mem_filter.mp hpIL
          rw [permSymm_apply_lineL, cremonaTopThree_apply] at hyk
          have h0q : memPair 0 (mkPair (σ p.1.1) (σ p.1.2) (σ.injective.ne p.2.ne)) := by
            rw [memPair_mkPair, ← hσ_c]
            exact hcp.imp (congrArg σ) (congrArg σ)
          have hnot : ∀ q : PairSix, memPair 0 q →
              ∀ k : Fin 6, cremonaTopThreeFun (.lineL q) ≠ .lineE k := by decide
          exact hnot _ h0q k hyk
      have hJ'_ind : coSchlafliGraph.IsIndepSet (J' : Set CoSchlafliVert) := by
        intro u hu v hv huv hadj
        rw [Finset.mem_coe, Finset.mem_image] at hu hv
        obtain ⟨u₀, hu₀, rfl⟩ := hu; obtain ⟨v₀, hv₀, rfl⟩ := hv
        exact hInd hu₀ hv₀ (fun h ↦ huv (congrArg φ₀ h)) (φ₀.map_rel_iff.mp hadj)
      have hJ'_card : J'.card = 6 := by
        rw [Finset.card_image_of_injective _ φ₀.injective, h6]
      obtain ⟨ψ, hψ⟩ := aut_of_disjoint_lineE_six hJ'_ind hJ'_noE hJ'_card
      refine ⟨φ₀.trans ψ, ?_⟩
      have himg : I.image (φ₀.trans ψ) = J'.image ψ := by ext z; simp [J', Finset.mem_image]
      rw [himg, hψ]
    · have hnoG : ∀ i : Fin 6, .lineG i ∉ I := fun i hi ↦
        hG ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      let J := I.image swapEG
      have hJ_noE : ∀ i : Fin 6, .lineE i ∉ J := by
        intro i hi
        obtain ⟨x, hxI, hxi⟩ := Finset.mem_image.mp hi
        cases x with
        | lineE k => cases hxi
        | lineG k => injection hxi with hk; subst hk; exact hnoG k hxI
        | lineL p => cases hxi
      have hJ_ind : coSchlafliGraph.IsIndepSet (J : Set CoSchlafliVert) := by
        intro u hu v hv huv hadj
        rw [Finset.mem_coe, Finset.mem_image] at hu hv
        obtain ⟨u₀, hu₀, rfl⟩ := hu; obtain ⟨v₀, hv₀, rfl⟩ := hv
        exact hInd hu₀ hv₀ (fun h ↦ huv (congrArg swapEG h)) (swapEG.map_rel_iff.mp hadj)
      have hJ_card : J.card = I.card := Finset.card_image_of_injective _ swapEG.injective
      obtain ⟨hle, _⟩ := indep_disjoint_lineE hJ_ind hJ_noE
      refine ⟨by omega, fun h6 ↦ ?_⟩
      obtain ⟨ψ, hψ⟩ := aut_of_disjoint_lineE_six hJ_ind hJ_noE (by omega)
      refine ⟨swapEG.trans ψ, ?_⟩
      have himg : I.image (swapEG.trans ψ) = J.image ψ := by ext z; simp [J, Finset.mem_image]
      rw [himg, hψ]
  · have hnoE : ∀ i : Fin 6, .lineE i ∉ I := fun i hi ↦
      hE ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    exact ⟨(indep_disjoint_lineE hInd hnoE).1, aut_of_disjoint_lineE_six hInd hnoE⟩

private def compressFin {n : ℕ} (a x : Fin (n + 1)) (hx : x ≠ a) : Fin n :=
  if h : x.val < a.val then
    ⟨x.val, by have := a.isLt; omega⟩
  else
    ⟨x.val - 1, by
      have := x.isLt
      have : x.val ≠ a.val := fun e ↦ hx (Fin.ext e)
      omega⟩

private lemma compressFin_injective {n : ℕ} (a : Fin (n + 1)) {x y : Fin (n + 1)}
    (hx : x ≠ a) (hy : y ≠ a) (heq : compressFin a x hx = compressFin a y hy) : x = y := by
  have hv := congrArg Fin.val heq
  dsimp [compressFin] at hv
  have hxa : x.val ≠ a.val := fun h ↦ hx (Fin.ext h)
  have hya : y.val ≠ a.val := fun h ↦ hy (Fin.ext h)
  split_ifs at hv <;> simp only at hv
  · exact Fin.ext hv
  · omega
  · omega
  · exact Fin.ext (by omega)

private def residualForbiddenSet : Finset CoSchlafliVert :=
  lineEFinset ∪
    ({.lineG 3, .lineG 4, .lineG 5,
      .lineL ⟨(0, 1), by decide⟩, .lineL ⟨(0, 2), by decide⟩,
      .lineL ⟨(1, 2), by decide⟩} : Finset CoSchlafliVert)

private lemma fin_three_exhaust {a b c x : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxa : x ≠ a) (hxb : x ≠ b) : x = c := by
  have := a.isLt; have := b.isLt; have := c.isLt; have := x.isLt
  have : a.val ≠ b.val := fun e ↦ hab (Fin.ext e)
  have : a.val ≠ c.val := fun e ↦ hac (Fin.ext e)
  have : b.val ≠ c.val := fun e ↦ hbc (Fin.ext e)
  have : x.val ≠ a.val := fun e ↦ hxa (Fin.ext e)
  have : x.val ≠ b.val := fun e ↦ hxb (Fin.ext e)
  exact Fin.ext (by omega)

/-- On the 15 vertices outside `residualForbiddenSet`, no proper `3`-coloring exists. -/
private lemma not_three_colorable_residual_fifteen
    (f : CoSchlafliVert → Fin 3)
    (hf : ∀ u v : CoSchlafliVert, u ∉ residualForbiddenSet → v ∉ residualForbiddenSet →
      coSchlafliGraph.Adj u v → f u ≠ f v) : False := by
  let g0 : CoSchlafliVert := .lineG 0
  let mkL (a b : Fin 6) (h : a < b) : CoSchlafliVert := .lineL ⟨(a, b), h⟩
  let p03 := mkL 0 3 (by decide); let p04 := mkL 0 4 (by decide); let p05 := mkL 0 5 (by decide)
  let p13 := mkL 1 3 (by decide); let p14 := mkL 1 4 (by decide); let p15 := mkL 1 5 (by decide)
  let p23 := mkL 2 3 (by decide); let p25 := mkL 2 5 (by decide); let p34 := mkL 3 4 (by decide)
  have ne_of_adj {u v : CoSchlafliVert} (hu : u ∉ residualForbiddenSet)
      (hv : v ∉ residualForbiddenSet) (h : coSchlafliGraph.Adj u v) : f u ≠ f v := hf u v hu hv h
  have c01 : f p03 ≠ f p14 := ne_of_adj (by decide) (by decide) (by decide)
  have c02 : f p03 ≠ f p25 := ne_of_adj (by decide) (by decide) (by decide)
  have c12 : f p14 ≠ f p25 := ne_of_adj (by decide) (by decide) (by decide)
  have tri2 : ∀ x : Fin 3, x ≠ f p03 → x ≠ f p14 → x = f p25 :=
    fun _ ↦ fin_three_exhaust c01 c02 c12
  have tri0 : ∀ x : Fin 3, x ≠ f p14 → x ≠ f p25 → x = f p03 :=
    fun _ ↦ fin_three_exhaust c12 c01.symm c02.symm
  have tri1 : ∀ x : Fin 3, x ≠ f p03 → x ≠ f p25 → x = f p14 :=
    fun _ ↦ fin_three_exhaust c02 c01 c12.symm
  have h04_ne_25 : f p04 ≠ f p25 := ne_of_adj (by decide) (by decide) (by decide)
  have h13_ne_25 : f p13 ≠ f p25 := ne_of_adj (by decide) (by decide) (by decide)
  have h04_ne_13 : f p04 ≠ f p13 := ne_of_adj (by decide) (by decide) (by decide)
  have h04_cases : f p04 = f p03 ∨ f p04 = f p14 := by
    by_contra h; push Not at h; exact h04_ne_25 (tri2 (f p04) h.1 h.2)
  rcases h04_cases with h04_eq0 | h04_eq1
  · have h23_eq2 : f p23 = f p25 :=
      tri2 (f p23) (h04_eq0 ▸ ne_of_adj (by decide) (by decide) (by decide))
        (ne_of_adj (by decide) (by decide) (by decide))
    have h05_eq0 : f p05 = f p03 :=
      tri0 (f p05) (ne_of_adj (by decide) (by decide) (by decide))
        (h23_eq2 ▸ ne_of_adj (by decide) (by decide) (by decide))
    have h15_eq1 : f p15 = f p14 :=
      tri1 (f p15) (ne_of_adj (by decide) (by decide) (by decide))
        (h23_eq2 ▸ ne_of_adj (by decide) (by decide) (by decide))
    exact ne_of_adj (u := p34) (v := p25) (by decide) (by decide) (by decide)
      (tri2 (f p34) (h05_eq0 ▸ ne_of_adj (by decide) (by decide) (by decide))
        (h15_eq1 ▸ ne_of_adj (by decide) (by decide) (by decide)))
  · have h13_eq0 : f p13 = f p03 := tri0 (f p13) (h04_eq1 ▸ h04_ne_13.symm) h13_ne_25
    have h05_eq2 : f p05 = f p25 :=
      tri2 (f p05) (h13_eq0 ▸ ne_of_adj (by decide) (by decide) (by decide))
        (ne_of_adj (by decide) (by decide) (by decide))
    exact (h05_eq2 ▸ ne_of_adj (u := g0) (v := p05) (by decide) (by decide) (by decide))
      (tri2 (f g0) (ne_of_adj (by decide) (by decide) (by decide))
        (h04_eq1 ▸ ne_of_adj (by decide) (by decide) (by decide)))

/-- `coSchlafliGraph` is not `5`-colorable. -/
theorem not_colorable_five_coSchlafliGraph : ¬ coSchlafliGraph.Colorable 5 := by
  rintro ⟨c⟩
  let cls5 (m : Fin 5) : Finset CoSchlafliVert := Finset.univ.filter (fun v ↦ c v = m)
  have hcls5_ind : ∀ m : Fin 5, coSchlafliGraph.IsIndepSet (cls5 m : Set CoSchlafliVert) := by
    intro m u hu v hv _ hadj
    rw [Finset.mem_coe, Finset.mem_filter] at hu hv
    exact c.valid hadj (hu.2.trans hv.2.symm)
  have hcls5_le : ∀ m : Fin 5, (cls5 m).card ≤ 6 :=
    fun m ↦ (indep_card_le_six_and_aut (hcls5_ind m)).1
  have hsum5 : ∑ m : Fin 5, (cls5 m).card = 27 := by
    have h := Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)
    simpa [cls5, card_coSchlafliVert] using h.symm
  have hex6 : ∃ m₀ : Fin 5, (cls5 m₀).card = 6 := by
    by_contra hall; push Not at hall
    have hle5 : ∀ m : Fin 5, (cls5 m).card ≤ 5 := fun m ↦ by
      have := hcls5_le m; have := hall m; omega
    have : ∑ m : Fin 5, (cls5 m).card ≤ 25 :=
      (Finset.sum_le_sum fun m _ ↦ hle5 m).trans (by decide)
    omega
  obtain ⟨m₀, hm₀⟩ := hex6
  obtain ⟨φ, hφE⟩ := (indep_card_le_six_and_aut (hcls5_ind m₀)).2 hm₀
  let c₁ : coSchlafliGraph.Coloring (Fin 5) := c.comp φ.symm.toHom
  have hc₁_m₀ : ∀ v : CoSchlafliVert, c₁ v = m₀ ↔ v ∈ lineEFinset := by
    intro v
    change c (φ.symm v) = m₀ ↔ v ∈ lineEFinset
    rw [← hφE, Finset.mem_image]
    exact ⟨fun hcv ↦ ⟨φ.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcv⟩,
        φ.apply_symm_apply v⟩,
      fun ⟨w, hw, hweq⟩ ↦ by subst hweq; rw [φ.symm_apply_apply]; exact (Finset.mem_filter.mp hw).2⟩
  let c₄ : { v : CoSchlafliVert // v ∉ lineEFinset } → Fin 4 := fun ⟨v, hv⟩ ↦
    compressFin m₀ (c₁ v) (mt (hc₁_m₀ v).mp hv)
  have hc₄_valid : ∀ u v : { v : CoSchlafliVert // v ∉ lineEFinset },
      coSchlafliGraph.Adj u.1 v.1 → c₄ u ≠ c₄ v := fun u v hadj heq ↦
    c₁.valid hadj (compressFin_injective m₀ _ _ heq)
  let cls4 (r : Fin 4) : Finset CoSchlafliVert :=
    (Finset.univ.filter (fun v : { v // v ∉ lineEFinset } ↦ c₄ v = r)).map
      ⟨Subtype.val, Subtype.val_injective⟩
  have hcls4_noE : ∀ (r : Fin 4) (i : Fin 6), .lineE i ∉ cls4 r := by
    intro r i hmem
    obtain ⟨⟨v, hv⟩, _, hveq⟩ := Finset.mem_map.mp hmem
    dsimp at hveq; subst hveq
    exact hv (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  have hcls4_ind : ∀ r : Fin 4, coSchlafliGraph.IsIndepSet (cls4 r : Set CoSchlafliVert) := by
    intro r u hu v hv _ hadj
    rw [Finset.mem_coe, Finset.mem_map] at hu hv
    obtain ⟨u', hu', rfl⟩ := hu; obtain ⟨v', hv', rfl⟩ := hv
    exact hc₄_valid u' v' hadj
      ((Finset.mem_filter.mp hu').2.trans (Finset.mem_filter.mp hv').2.symm)
  have hcls4_le : ∀ r : Fin 4, (cls4 r).card ≤ 6 :=
    fun r ↦ (indep_disjoint_lineE (hcls4_ind r) (hcls4_noE r)).1
  have hsum4 : ∑ r : Fin 4, (cls4 r).card = 21 := by
    have hcard_sub : Fintype.card { v : CoSchlafliVert // v ∉ lineEFinset } = 21 := by
      rw [Fintype.card_subtype_compl, card_coSchlafliVert, Fintype.card_coe, card_lineEFinset]
    have h := Finset.card_eq_sum_card_fiberwise (f := c₄) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)
    simp only [cls4, Finset.card_map]
    simpa [hcard_sub] using h.symm
  have hex4_6 : ∃ r₀ : Fin 4, (cls4 r₀).card = 6 := by
    by_contra hall; push Not at hall
    have hle5 : ∀ r : Fin 4, (cls4 r).card ≤ 5 := fun r ↦ by
      have := hcls4_le r; have := hall r; omega
    have : ∑ r : Fin 4, (cls4 r).card ≤ 20 :=
      (Finset.sum_le_sum fun r _ ↦ hle5 r).trans (by decide)
    omega
  obtain ⟨r₀, hr₀⟩ := hex4_6
  have hc₄_r₀ : ∀ v : { v // v ∉ lineEFinset }, c₄ v = r₀ ↔ v.1 ∈ cls4 r₀ := fun v ↦ by simp [cls4]
  rcases (indep_disjoint_lineE (hcls4_ind r₀) (hcls4_noE r₀)).2 hr₀ with hG_all | ⟨A, hA3, hclsA⟩
  · -- Case α: `cls4 r₀ = lineGFinset`, leaving 3 color classes on the 15 vertices of `L`.
    let c₃ : PairSix → Fin 3 := fun p ↦
      have hpE : CoSchlafliVert.lineL p ∉ lineEFinset := fun h ↦ by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h; cases hi
      have hpG : CoSchlafliVert.lineL p ∉ cls4 r₀ := fun h ↦ by
        rw [hG_all] at h; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h; cases hi
      compressFin r₀ (c₄ ⟨.lineL p, hpE⟩) (mt (hc₄_r₀ ⟨.lineL p, hpE⟩).mp hpG)
    have hc₃_int : ∀ (s : Fin 3) (p q : PairSix), c₃ p = s → c₃ q = s →
        ¬ coSchlafliAdj (.lineL p) (.lineL q) := by
      intro s p q hp hq hadj
      have hpE : CoSchlafliVert.lineL p ∉ lineEFinset := fun h ↦ by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h; cases hi
      have hqE : CoSchlafliVert.lineL q ∉ lineEFinset := fun h ↦ by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h; cases hi
      exact hc₄_valid ⟨.lineL p, hpE⟩ ⟨.lineL q, hqE⟩ ((coSchlafliGraph_adj _ _).mpr hadj)
        (compressFin_injective r₀ _ _ (hp.trans hq.symm))
    let clsL (s : Fin 3) : Finset PairSix := Finset.univ.filter (fun p ↦ c₃ p = s)
    have hclsL_bounds : ∀ s : Fin 3, (clsL s).card ≤ 5 ∧
        ((clsL s).card = 5 → ∃ a : Fin 6, clsL s = Finset.univ.filter (fun p ↦ memPair a p)) := by
      intro s
      have hU6 : (Finset.univ : Finset (Fin 6)).card = 6 := Fintype.card_fin 6
      obtain ⟨_, _, _, _, hb5⟩ := intersecting_pairs_bounds (U := Finset.univ)
        (fun p hp q hq ↦ hc₃_int s p q (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2)
        (fun _ _ ↦ ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
      obtain ⟨hle, heq⟩ := hb5 (by omega)
      rw [hU6] at hle heq
      exact ⟨hle, fun h5 ↦ let ⟨a, _, ha⟩ := heq h5; ⟨a, by simpa using ha⟩⟩
    have hsumL : (clsL 0).card + (clsL 1).card + (clsL 2).card = 15 := by
      have h15 : Fintype.card PairSix = 15 := by decide
      have h := Finset.card_eq_sum_card_fiberwise (f := c₃) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)
      rw [Finset.card_univ, h15, Fin.sum_univ_three] at h
      exact h.symm
    have h0 := (hclsL_bounds 0).1; have h1 := (hclsL_bounds 1).1; have h2 := (hclsL_bounds 2).1
    obtain ⟨a₀, ha₀⟩ := (hclsL_bounds 0).2 (by omega)
    obtain ⟨a₁, ha₁⟩ := (hclsL_bounds 1).2 (by omega)
    obtain ⟨a₂, ha₂⟩ := (hclsL_bounds 2).2 (by omega)
    let T : Finset (Fin 6) := {a₀, a₁, a₂}
    let rem : Finset (Fin 6) := Finset.univ \ T
    have hrem : 2 ≤ rem.card := by
      have hle3 : T.card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_insert_le _ _).trans (by simp)) 1)
      have hsd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
      have hu6 : (Finset.univ : Finset (Fin 6)).card = 6 := Fintype.card_fin 6
      dsimp only [rem]; omega
    obtain ⟨t, ht_sub, ht2⟩ := Finset.exists_subset_card_eq hrem
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp ht2
    have hx_rem : x ∈ rem := ht_sub (Finset.mem_insert_self x {y})
    have hy_rem : y ∈ rem := ht_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    simp only [rem, T, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hx_rem hy_rem
    let p := mkPair x y hxy
    have hp0 : ¬ memPair a₀ p := by
      rw [memPair_mkPair]; push Not; exact ⟨Ne.symm hx_rem.1, Ne.symm hy_rem.1⟩
    have hp1 : ¬ memPair a₁ p := by
      rw [memPair_mkPair]; push Not; exact ⟨Ne.symm hx_rem.2.1, Ne.symm hy_rem.2.1⟩
    have hp2 : ¬ memPair a₂ p := by
      rw [memPair_mkPair]; push Not; exact ⟨Ne.symm hx_rem.2.2, Ne.symm hy_rem.2.2⟩
    have hp_mem : p ∈ clsL (c₃ p) := Finset.mem_filter.mpr ⟨Finset.mem_univ p, rfl⟩
    have hc_cases : c₃ p = 0 ∨ c₃ p = 1 ∨ c₃ p = 2 := by
      have hlt := (c₃ p).isLt
      rcases (by omega : (c₃ p).val = 0 ∨ (c₃ p).val = 1 ∨ (c₃ p).val = 2) with h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    rcases hc_cases with hc | hc | hc
    · rw [hc, ha₀] at hp_mem; exact hp0 (Finset.mem_filter.mp hp_mem).2
    · rw [hc, ha₁] at hp_mem; exact hp1 (Finset.mem_filter.mp hp_mem).2
    · rw [hc, ha₂] at hp_mem; exact hp2 (Finset.mem_filter.mp hp_mem).2
  · -- Case β: `cls4 r₀` is a `(3, 3)` `G`-set on `A` (`A.card = 3`).
    obtain ⟨σ, hσ⟩ := exists_perm_map_three_set hA3
    have hmap_notE : ∀ v : CoSchlafliVert, v ∉ residualForbiddenSet →
        (permSymm σ).symm v ∉ lineEFinset := fun v hv hmem ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
      have hvE : v = .lineE (σ i) :=
        ((permSymm σ).apply_symm_apply v).symm.trans (congrArg (permSymm σ) hi).symm
      exact hv (Finset.mem_union_left _ (hvE ▸ Finset.mem_image.mpr ⟨σ i, Finset.mem_univ _, rfl⟩))
    have hmap_notCls : ∀ v : CoSchlafliVert, v ∉ residualForbiddenSet →
        (permSymm σ).symm v ∉ cls4 r₀ := fun v hv hmem ↦ by
      rw [hclsA] at hmem
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and] at hmem
      rcases hmem with ⟨i, hiA, hi_eq⟩ | ⟨p, ⟨hp1, hp2⟩, hp_eq⟩
      · have hvG : v = .lineG (σ i) :=
          ((permSymm σ).apply_symm_apply v).symm.trans (congrArg (permSymm σ) hi_eq).symm
        have hσi : σ i ∈ ({3, 4, 5} : Finset (Fin 6)) := (hσ i).mpr hiA
        apply hv (Finset.mem_union_right _ _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hσi
        rcases hσi with hk | hk | hk <;> (rw [hvG, hk]; decide)
      · have hvL : v = .lineL (mkPair (σ p.1.1) (σ p.1.2) (σ.injective.ne p.2.ne)) :=
          ((permSymm σ).apply_symm_apply v).symm.trans (congrArg (permSymm σ) hp_eq).symm
        obtain ⟨hq1, hq2⟩ := mkPair_notMem_of_iff hσ hp1 hp2
        have hq_mem : ∀ q : PairSix, q.1.1 ∉ ({3, 4, 5} : Finset (Fin 6)) →
            q.1.2 ∉ ({3, 4, 5} : Finset (Fin 6)) →
            CoSchlafliVert.lineL q ∈
              ({.lineG 3, .lineG 4, .lineG 5, .lineL ⟨(0, 1), by decide⟩,
                .lineL ⟨(0, 2), by decide⟩, .lineL ⟨(1, 2), by decide⟩} :
                Finset CoSchlafliVert) := by decide
        exact hv (Finset.mem_union_right _ (hvL ▸ hq_mem _ hq1 hq2))
    let f : CoSchlafliVert → Fin 3 := fun v ↦
      if hv : v ∉ residualForbiddenSet then
        let w : { x : CoSchlafliVert // x ∉ lineEFinset } :=
          ⟨(permSymm σ).symm v, hmap_notE v hv⟩
        compressFin r₀ (c₄ w) (mt (hc₄_r₀ w).mp (hmap_notCls v hv))
      else 0
    refine not_three_colorable_residual_fifteen f fun u v hu hv hadj heq ↦ ?_
    dsimp [f] at heq
    rw [dite_eq_left_of_eq_true (eq_true hu), dite_eq_left_of_eq_true (eq_true hv)] at heq
    exact hc₄_valid ⟨_, hmap_notE u hu⟩ ⟨_, hmap_notE v hv⟩
      ((permSymm σ).symm.map_rel_iff.mpr hadj) (compressFin_injective r₀ _ _ heq)

/-- The chromatic number of `coSchlafliGraph` is `6`. -/
theorem chromaticNumber_coSchlafliGraph : coSchlafliGraph.chromaticNumber = (6 : ℕ∞) := by
  have h6 : (6 : ℕ∞) = (5 : ℕ) + 1 := rfl
  rw [h6, chromaticNumber_eq_iff_colorable_not_colorable]
  exact ⟨colorable_six_coSchlafliGraph, not_colorable_five_coSchlafliGraph⟩

/-- The chromatic number of `coSchlafliGraph` equals `optChiBound 3`. -/
theorem chromaticNumber_coSchlafliGraph_eq_optChiBound :
    coSchlafliGraph.chromaticNumber = (optChiBound 3 : ℕ∞) :=
  chromaticNumber_coSchlafliGraph

end Papers.arxiv_2405_17819
