module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luka Podrug, "Horadam cubes",
   arXiv:2410.03193, https://arxiv.org/abs/2410.03193. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03193.Decomposition
public import Papers.arxiv_2410_03193.Edges
public import PaperLib.Combinatorics.SimpleGraph.InducedCubePolynomial

import Mathlib.Tactic

/-!
# Cube Coefficients of Horadam Cubes (Theorem 11)

This module formalizes the cube-coefficient base cases and recurrence of Theorem 11 from
Section 7 (lines 967–978) of Luka Podrug, *"Horadam cubes"* (`arXiv:2410.03193v1`), under
standard Lean axioms (the cube polynomials, generating functions, cube numbers, and Table 3
appear in `SubcubesGF.lean`):

* **Dimensions `0` and `1` and base cases**: identifications
  `inducedCubeCount (horadamCube a b n) 0 = horadamCount a b n` (`horadamCubeCoeff_zero`) and
  `inducedCubeCount (horadamCube a b n) 1 = horadamEdgeCount a b n` (`horadamCubeCoeff_one`),
  together with exact cube coefficients at $n = 0$ and $n = 1$ and the integer-indexed extension
  `horadamCubeCoeffInt`;
* **Theorem 11 (`horadamCubeCoeff_add_two`, `horadamCubeCoeffInt_add_two`)**: proved via the
  spine-level function `horadamDecompLevel` on `HoradamVertex a b (n + 2)` (with `1 ≤ a` for
  cross-edge contributions), showing every induced subhypercube $Q_k \subseteq \Pi^{a,b}_{n+2}$
  lies either within a single level or spans two adjacent levels.

## Main declarations

* `Papers.arxiv_2410_03193.horadamCubeCoeffInt`,
  `Papers.arxiv_2410_03193.horadamCubeCoeff_zero`,
  `Papers.arxiv_2410_03193.horadamCubeCoeff_one`,
  `Papers.arxiv_2410_03193.horadamCubeCoeff_base_zero`,
  `Papers.arxiv_2410_03193.horadamCubeCoeff_base_one_zero`,
  `Papers.arxiv_2410_03193.horadamCubeCoeff_base_one_one`,
  `Papers.arxiv_2410_03193.horadamCubeCoeff_base_one_of_two_le`
* `Papers.arxiv_2410_03193.horadamDecompLevel`,
  `Papers.arxiv_2410_03193.horadamCubeCoeff_add_two`,
  `Papers.arxiv_2410_03193.horadamCubeCoeffInt_add_two`

## Source correspondence

Corresponds to Section 7 (lines 967–978) of `main.tex`
(`arXiv:2410.03193v1`), Theorem 11.

## Formalization notes

1. In `main.tex` line 974 (Theorem 11), the initial condition for $c_1$ is misprinted as
   $c_1(\Pi^{a,b}_n) = a - 1$ (with $n$ in place of $1$); for general $n$ this fails already at
   $a = 2, b = 1, n = 2$, where $c_1(\Pi^{2,1}_2) = e^{2,1}_2 = 5 \ne 1$. The intended base
   condition is $c_1(\Pi^{a,b}_1) = a - 1$ (`horadamCubeCoeff_base_one_one`), together with
   $c_0(\Pi^{a,b}_0) = 1$, $c_k(\Pi^{a,b}_0) = 0$ for $k \ge 1$, and $c_k(\Pi^{a,b}_1) = 0$ for
   $k \ge 2$.
2. Theorem 11 inherits the standing Section 2 assumption $a, b \ge 0$, yet requires $1 \le a$: when
   $a = 0$, $\Pi^{0,b}_1$ is the empty graph so $c_1(\Pi^{0,b}_1) = 0 \ne -1$, and at $b = 2$
   $c_1(\Pi^{0,2}_2) = e^{0,2}_2 = 1 \ne 2 = 0 \cdot c_1(\Pi^{0,2}_1) + 2 \cdot c_1(\Pi^{0,2}_0) +
   (-1) \cdot 0 + 2 \cdot 1$. Accordingly `1 ≤ a` is stated explicitly on
   `horadamCubeCoeff_add_two` and `horadamCubeCoeffInt_add_two`.
-/

public section

namespace Papers.arxiv_2410_03193

open SimpleGraph

/-! ### 1. Cube coefficients at dimensions `0` and `1` and base cases `n = 0, 1` -/

/-- Integer-indexed extension of `SimpleGraph.inducedCubeCount (horadamCube a b n)`, returning `0`
for negative indices `k < 0`. -/
noncomputable def horadamCubeCoeffInt (a b n : ℕ) (k : ℤ) : ℕ :=
  if 0 ≤ k then (horadamCube a b n).inducedCubeCount k.toNat else 0

/-- Definitional unfolding of `horadamCubeCoeffInt`. -/
theorem horadamCubeCoeffInt_def (a b n : ℕ) (k : ℤ) :
    horadamCubeCoeffInt a b n k =
      if 0 ≤ k then (horadamCube a b n).inducedCubeCount k.toNat else 0 := by
  rfl

/-- Agreement of `horadamCubeCoeffInt` with `SimpleGraph.inducedCubeCount` at nonnegative indices.
-/
@[simp, grind =]
theorem horadamCubeCoeffInt_ofNat (a b n k : ℕ) :
    horadamCubeCoeffInt a b n (k : ℤ) = (horadamCube a b n).inducedCubeCount k := by
  simp [horadamCubeCoeffInt_def]

/-- Vanishing of `horadamCubeCoeffInt` at negative integer indices. -/
@[simp, grind =]
theorem horadamCubeCoeffInt_neg (a b n : ℕ) {k : ℤ} (hk : k < 0) :
    horadamCubeCoeffInt a b n k = 0 := by
  have hnot : ¬ (0 : ℤ) ≤ k := by omega
  simp [horadamCubeCoeffInt_def, hnot]

/-- The `0`-th cube coefficient of `horadamCube a b n` equals `horadamCount a b n`. -/
theorem horadamCubeCoeff_zero (a b n : ℕ) :
    (horadamCube a b n).inducedCubeCount 0 = horadamCount a b n := by
  rw [inducedCubeCount_zero, Nat.card_eq_fintype_card, card_horadamVertex]

/-- The `1`-st cube coefficient of `horadamCube a b n` equals `horadamEdgeCount a b n`. -/
theorem horadamCubeCoeff_one (a b n : ℕ) :
    (horadamCube a b n).inducedCubeCount 1 = horadamEdgeCount a b n := by
  rw [inducedCubeCount_one_eq_card_edgeFinset, horadamEdgeCount_def]

/-- Base values at `n = 0`: `c_0(Π^{a,b}_0) = 1` and `c_k(Π^{a,b}_0) = 0` for `k ≥ 1`. -/
theorem horadamCubeCoeff_base_zero (a b k : ℕ) :
    (horadamCube a b 0).inducedCubeCount k = if k = 0 then 1 else 0 := by
  cases k with
  | zero => simp
  | succ m =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    rw [horadamCube_zero_eq_bot, inducedCubeCount_bot (Nat.succ_pos m)]

/-- At `n = 1`, `c_0(Π^{a,b}_1) = a`. -/
theorem horadamCubeCoeff_base_one_zero (a b : ℕ) :
    (horadamCube a b 1).inducedCubeCount 0 = a := by
  rw [horadamCubeCoeff_zero, horadamCount_one]

/-- Repaired Theorem 11 base condition at `n = 1`: `c_1(Π^{a,b}_1) = a - 1`. -/
theorem horadamCubeCoeff_base_one_one (a b : ℕ) :
    (horadamCube a b 1).inducedCubeCount 1 = a - 1 := by
  rw [horadamCubeCoeff_one, horadamEdgeCount_one]

private lemma not_isInducedHypercube_pathGraph {a m : ℕ} (S : Set (Fin a)) :
    ¬ (pathGraph a).IsInducedHypercube (m + 2) S := by
  intro hS
  obtain ⟨φ⟩ := isInducedHypercube_iff.mp hS
  let ψ := φ.symm
  let z : Fin (m + 2) → Bool := fun _ ↦ false
  let e0 : Fin (m + 2) → Bool := Function.update z 0 true
  let e1 : Fin (m + 2) → Bool := Function.update z 1 true
  let e01 : Fin (m + 2) → Bool := Function.update e0 1 true
  have hne01 : (0 : Fin (m + 2)) ≠ 1 := by simp
  have hadj_z0 : (hypercubeGraph (m + 2)).Adj z e0 :=
    adj_hypercubeGraph_update z 0 (by simp [z])
  have hadj_z1 : (hypercubeGraph (m + 2)).Adj z e1 :=
    adj_hypercubeGraph_update z 1 (by simp [z])
  have hadj_001 : (hypercubeGraph (m + 2)).Adj e0 e01 :=
    adj_hypercubeGraph_update e0 1 (by simp [e0, z, hne01.symm])
  have hadj_101 : (hypercubeGraph (m + 2)).Adj e1 e01 := by
    have heq : e01 = Function.update e1 0 true := by
      ext j
      by_cases hj0 : j = 0
      · subst hj0; simp [e01, e0, e1, hne01]
      · by_cases hj1 : j = 1
        · subst hj1; simp [e01, e1]
        · simp [e01, e0, e1, hj0, hj1]
    rw [heq]
    exact adj_hypercubeGraph_update e1 0 (by simp [e1, z, hne01])
  have hG0 : (pathGraph a).Adj (ψ z).1 (ψ e0).1 := ψ.map_adj_iff.mpr hadj_z0
  have hG1 : (pathGraph a).Adj (ψ z).1 (ψ e1).1 := ψ.map_adj_iff.mpr hadj_z1
  have hG01 : (pathGraph a).Adj (ψ e0).1 (ψ e01).1 := ψ.map_adj_iff.mpr hadj_001
  have hG11 : (pathGraph a).Adj (ψ e1).1 (ψ e01).1 := ψ.map_adj_iff.mpr hadj_101
  have hne_z_01 : (ψ z).1 ≠ (ψ e01).1 := by
    intro h
    have heq := congrFun (ψ.injective (Subtype.ext h)) 0
    simp [z, e01, e0, hne01] at heq
  have hne_e0_e1 : (ψ e0).1 ≠ (ψ e1).1 := by
    intro h
    have heq := congrFun (ψ.injective (Subtype.ext h)) 0
    simp [e0, e1, z, hne01] at heq
  rw [pathGraph_adj] at hG0 hG1 hG01 hG11
  omega

/-- For `k ≥ 2`, `horadamCube a b 1` (isomorphic to `pathGraph a`) has no induced `Q_k`:
`c_k(Π^{a,b}_1) = 0`. -/
theorem horadamCubeCoeff_base_one_of_two_le (a b : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    (horadamCube a b 1).inducedCubeCount k = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [(horadamCubeOneIsoPathGraph a b).inducedCubeCount_eq (m + 2), inducedCubeCount_def,
    Nat.card_eq_zero]
  exact Or.inl ⟨fun ⟨S, hS⟩ ↦ not_isInducedHypercube_pathGraph S hS⟩

/-! ### 2. Spine-level function and level-rigidity for `Π^{a,b}_{n+2}` -/

/-- Spine-level function on `HoradamVertex a b (n + 2)`: maps `kα` (`0 ≤ k < a`) to
`a - 1 - k` and `0(a+l)β` (`0 ≤ l < b`) to `a + l`. -/
def horadamDecompLevel {a b n : ℕ} (v : HoradamVertex a b (n + 2)) : ℕ :=
  match horadamVertexDecompEquiv a b n v with
  | Sum.inl (x, _) => a - 1 - x.val
  | Sum.inr (y, _) => a + y.val

/-- Definitional unfolding of `horadamDecompLevel`. -/
theorem horadamDecompLevel_def {a b n : ℕ} (v : HoradamVertex a b (n + 2)) :
    horadamDecompLevel v =
      match horadamVertexDecompEquiv a b n v with
      | Sum.inl (x, _) => a - 1 - x.val
      | Sum.inr (y, _) => a + y.val := by
  rfl

private lemma horadamDecompLevel_eq_inl {a b n : ℕ}
    {v : HoradamVertex a b (n + 2)} {x : Fin a} {w : HoradamVertex a b (n + 1)}
    (h : horadamVertexDecompEquiv a b n v = Sum.inl (x, w)) :
    horadamDecompLevel v = a - 1 - x.val := by
  rw [horadamDecompLevel_def, h]

private lemma horadamDecompLevel_eq_inr {a b n : ℕ}
    {v : HoradamVertex a b (n + 2)} {y : Fin b} {w : HoradamVertex a b n}
    (h : horadamVertexDecompEquiv a b n v = Sum.inr (y, w)) :
    horadamDecompLevel v = a + y.val := by
  rw [horadamDecompLevel_def, h]

@[simp, grind =]
theorem horadamDecompLevel_consSingle {a b n x : ℕ} (hx : x < a)
    (w : HoradamVertex a b (n + 1)) :
    horadamDecompLevel (horadamVertexConsSingle hx w) = a - 1 - x := by
  rw [horadamDecompLevel_def, horadamVertexDecompEquiv_apply_consSingle]

@[simp, grind =]
theorem horadamDecompLevel_consPair {a b n l : ℕ} (hla : a ≤ l) (hlb : l < a + b)
    (w : HoradamVertex a b n) :
    horadamDecompLevel (horadamVertexConsPair hla hlb w) = l := by
  rw [horadamDecompLevel_def, horadamVertexDecompEquiv_apply_consPair hla hlb]
  exact Nat.add_sub_of_le hla

/-- Every `horadamDecompLevel` value is strictly less than `a + b`. -/
theorem horadamDecompLevel_lt {a b n : ℕ} (v : HoradamVertex a b (n + 2)) :
    horadamDecompLevel v < a + b := by
  rcases h : horadamVertexDecompEquiv a b n v with ⟨x, w⟩ | ⟨y, w⟩
  · rw [horadamDecompLevel_eq_inl h]; omega
  · rw [horadamDecompLevel_eq_inr h]; omega

/-- Every edge in `horadamCube a b (n + 2)` changes `horadamDecompLevel` by `0` or `±1`. -/
theorem horadamDecompLevel_adj {a b n : ℕ} {u v : HoradamVertex a b (n + 2)}
    (hadj : (horadamCube a b (n + 2)).Adj u v) :
    horadamDecompLevel u = horadamDecompLevel v ∨
      horadamDecompLevel u + 1 = horadamDecompLevel v ∨
      horadamDecompLevel v + 1 = horadamDecompLevel u := by
  set e := horadamVertexDecompEquiv a b n
  have hadj' := (horadamCube_decomp_adj_iff a b n u v).mp hadj
  rcases hadj' with hsum | ⟨_, _, w, hs⟩
  · rcases h1 : e u with ⟨x₁, w₁⟩ | ⟨y₁, w₁⟩ <;> rcases h2 : e v with ⟨x₂, w₂⟩ | ⟨y₂, w₂⟩
    · rw [h1, h2, sum_adj_inl, boxProd_adj, pathGraph_adj] at hsum
      dsimp only at hsum
      have heu := horadamDecompLevel_eq_inl h1
      have hev := horadamDecompLevel_eq_inl h2
      rcases hsum with ⟨hdiff, _⟩ | ⟨_, hfx⟩
      · omega
      · left; rw [heu, hev, hfx]
    · rw [h1, h2] at hsum; simp at hsum
    · rw [h1, h2] at hsum; simp at hsum
    · rw [h1, h2, sum_adj_inr, boxProd_adj, pathGraph_adj] at hsum
      dsimp only at hsum
      have heu := horadamDecompLevel_eq_inr h1
      have hev := horadamDecompLevel_eq_inr h2
      rcases hsum with ⟨hdiff, _⟩ | ⟨_, hfy⟩
      · omega
      · left; rw [heu, hev, hfy]
  · rcases Sym2.eq_iff.mp hs with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · have heu := horadamDecompLevel_eq_inl hl
      have hev := horadamDecompLevel_eq_inr hr
      dsimp only at heu hev
      right; left; omega
    · have heu := horadamDecompLevel_eq_inr hl
      have hev := horadamDecompLevel_eq_inl hr
      dsimp only at heu hev
      right; right; omega

private lemma horadamDecompLevel_adj_unique_of_ne {a b n : ℕ}
    {u v₁ v₂ : HoradamVertex a b (n + 2)}
    (h1 : (horadamCube a b (n + 2)).Adj u v₁)
    (h2 : (horadamCube a b (n + 2)).Adj u v₂)
    (h12 : horadamDecompLevel v₁ = horadamDecompLevel v₂)
    (hne : horadamDecompLevel v₁ ≠ horadamDecompLevel u) :
    v₁ = v₂ := by
  set e := horadamVertexDecompEquiv a b n
  have hu : u = e.symm (e u) := (e.symm_apply_apply u).symm
  have hv₁ : v₁ = e.symm (e v₁) := (e.symm_apply_apply v₁).symm
  have hv₂ : v₂ = e.symm (e v₂) := (e.symm_apply_apply v₂).symm
  rcases h_e1 : e v₁ with ⟨x₁, w₁⟩ | ⟨y₁, w₁⟩ <;> rcases h_e2 : e v₂ with ⟨x₂, w₂⟩ | ⟨y₂, w₂⟩
  · have hl1 := horadamDecompLevel_eq_inl h_e1
    have hl2 := horadamDecompLevel_eq_inl h_e2
    have hx12 : x₁ = x₂ := Fin.ext (by omega)
    subst hx12
    rcases h_eu : e u with ⟨x₀, w₀⟩ | ⟨y₀, w₀⟩
    · have hlu := horadamDecompLevel_eq_inl h_eu
      have hx01 : x₀ ≠ x₁ := by
        intro hx; subst hx; exact hne (by omega)
      have h1' := (horadamCube_decomp_adj_iff a b n u v₁).mp h1
      have h2' := (horadamCube_decomp_adj_iff a b n u v₂).mp h2
      rw [h_eu, h_e1, sum_adj_inl, boxProd_adj, pathGraph_adj] at h1'
      rw [h_eu, h_e2, sum_adj_inl, boxProd_adj, pathGraph_adj] at h2'
      have hw1 : w₀ = w₁ := by
        rcases h1' with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, _, _, hs⟩
        · exact h
        · exact (hx01 h).elim
        · rcases Sym2.eq_iff.mp hs with ⟨_, hc⟩ | ⟨hc, _⟩ <;> cases hc
      have hw2 : w₀ = w₂ := by
        rcases h2' with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, _, _, hs⟩
        · exact h
        · exact (hx01 h).elim
        · rcases Sym2.eq_iff.mp hs with ⟨_, hc⟩ | ⟨hc, _⟩ <;> cases hc
      apply e.injective
      rw [h_e1, h_e2, ← hw1, ← hw2]
    · rw [hu, hv₁, h_eu, h_e1, adj_comm, horadamVertexDecompEquiv_symm_inr,
        horadamVertexDecompEquiv_symm_inl, horadamCube_decomp_cross_edges] at h1
      rw [hu, hv₂, h_eu, h_e2, adj_comm, horadamVertexDecompEquiv_symm_inr,
        horadamVertexDecompEquiv_symm_inl, horadamCube_decomp_cross_edges] at h2
      rcases h1 with ⟨_, _, _, _, hw1⟩
      rcases h2 with ⟨_, _, _, _, hw2⟩
      apply e.injective
      rw [h_e1, h_e2, hw1, hw2]
  · exfalso
    have hl1 := horadamDecompLevel_eq_inl h_e1
    have hl2 := horadamDecompLevel_eq_inr h_e2
    omega
  · exfalso
    have hl1 := horadamDecompLevel_eq_inr h_e1
    have hl2 := horadamDecompLevel_eq_inl h_e2
    omega
  · have hl1 := horadamDecompLevel_eq_inr h_e1
    have hl2 := horadamDecompLevel_eq_inr h_e2
    have hy12 : y₁ = y₂ := Fin.ext (by omega)
    subst hy12
    rcases h_eu : e u with ⟨x₀, w₀⟩ | ⟨y₀, w₀⟩
    · rw [hu, hv₁, h_eu, h_e1, horadamVertexDecompEquiv_symm_inl,
        horadamVertexDecompEquiv_symm_inr, horadamCube_decomp_cross_edges] at h1
      rw [hu, hv₂, h_eu, h_e2, horadamVertexDecompEquiv_symm_inl,
        horadamVertexDecompEquiv_symm_inr, horadamCube_decomp_cross_edges] at h2
      rcases h1 with ⟨_, _, _, _, hw1⟩
      rcases h2 with ⟨_, _, _, _, hw2⟩
      have hw12 : w₁ = w₂ := by
        have hcon := hw1.symm.trans hw2
        have ht := congrArg (fun v : HoradamVertex a b (n + 1) ↦ Fin.tail v.1) hcon
        rw [horadamVertexConsSingle_def, horadamVertexConsSingle_def, Fin.tail_cons,
          Fin.tail_cons] at ht
        exact Subtype.ext ht
      apply e.injective
      rw [h_e1, h_e2, hw12]
    · have hlu := horadamDecompLevel_eq_inr h_eu
      have hy01 : y₀ ≠ y₁ := by
        intro hy; subst hy; exact hne (by omega)
      have h1' := (horadamCube_decomp_adj_iff a b n u v₁).mp h1
      have h2' := (horadamCube_decomp_adj_iff a b n u v₂).mp h2
      rw [h_eu, h_e1, sum_adj_inr, boxProd_adj, pathGraph_adj] at h1'
      rw [h_eu, h_e2, sum_adj_inr, boxProd_adj, pathGraph_adj] at h2'
      have hw1 : w₀ = w₁ := by
        rcases h1' with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, _, _, hs⟩
        · exact h
        · exact (hy01 h).elim
        · rcases Sym2.eq_iff.mp hs with ⟨hc, _⟩ | ⟨_, hc⟩ <;> cases hc
      have hw2 : w₀ = w₂ := by
        rcases h2' with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, _, _, hs⟩
        · exact h
        · exact (hy01 h).elim
        · rcases Sym2.eq_iff.mp hs with ⟨hc, _⟩ | ⟨_, hc⟩ <;> cases hc
      apply e.injective
      rw [h_e1, h_e2, ← hw1, ← hw2]

private lemma four_cycle_level_propagate {a b n r : ℕ}
    {u v u' v' : HoradamVertex a b (n + 2)}
    (huv : (horadamCube a b (n + 2)).Adj u v)
    (huu' : (horadamCube a b (n + 2)).Adj u u')
    (hvv' : (horadamCube a b (n + 2)).Adj v v')
    (hu'v' : (horadamCube a b (n + 2)).Adj u' v')
    (hvu' : v ≠ u') (huv' : u ≠ v')
    (hLu : horadamDecompLevel u = r)
    (hLv : horadamDecompLevel v = r + 1) :
    horadamDecompLevel u' = r ∧ horadamDecompLevel v' = r + 1 := by
  have h1 := horadamDecompLevel_adj huu'
  have hLu' : horadamDecompLevel u' = r := by
    rcases h1 with h | h | h
    · exact h.symm.trans hLu
    · exact False.elim (hvu' (horadamDecompLevel_adj_unique_of_ne huv huu'
        (by omega) (by omega)))
    · exfalso
      have hv'_adj1 := horadamDecompLevel_adj hu'v'
      have hv'_adj2 := horadamDecompLevel_adj hvv'
      have hLv' : horadamDecompLevel v' = r := by omega
      exact huv' (horadamDecompLevel_adj_unique_of_ne (u := u')
        huu'.symm hu'v' (by omega) (by omega))
  refine ⟨hLu', ?_⟩
  have h21 := horadamDecompLevel_adj hu'v'
  have h22 := horadamDecompLevel_adj hvv'
  rcases h21 with h | h | h
  · exfalso
    exact huv' (horadamDecompLevel_adj_unique_of_ne huv.symm hvv' (by omega) (by omega))
  · omega
  · omega

private lemma hypercube_level_dichotomy {a b n k : ℕ}
    {S : Set (HoradamVertex a b (n + 2))}
    (ψ : hypercubeGraph k ≃g (horadamCube a b (n + 2)).induce S) :
    (∃ r < a + b, ∀ w : Fin k → Bool, horadamDecompLevel (ψ w).1 = r) ∨
      (∃ (i : Fin k) (b₀ : Bool) (r : ℕ), r + 1 < a + b ∧
        ∀ w : Fin k → Bool,
          (w i = b₀ → horadamDecompLevel (ψ w).1 = r) ∧
          (w i = !b₀ → horadamDecompLevel (ψ w).1 = r + 1)) := by
  by_cases hconst : ∀ u v : Fin k → Bool, (hypercubeGraph k).Adj u v →
      horadamDecompLevel (ψ u).1 = horadamDecompLevel (ψ v).1
  · left
    let z : Fin k → Bool := fun _ ↦ false
    refine ⟨horadamDecompLevel (ψ z).1, horadamDecompLevel_lt (ψ z).1, fun w ↦ ?_⟩
    obtain ⟨walk⟩ := (connected_hypercubeGraph k) z w
    have hwalk : ∀ x y : Fin k → Bool, (hypercubeGraph k).Walk x y →
        horadamDecompLevel (ψ y).1 = horadamDecompLevel (ψ x).1 := by
      intro x y wk
      induction wk with
      | nil => rfl
      | @cons a₁ b₁ _ hadj _ ih => exact ih.trans (hconst a₁ b₁ hadj).symm
    exact hwalk z w walk
  · right
    push Not at hconst
    obtain ⟨p₀, q₀, hpq, hne_lvl⟩ := hconst
    have hadjG : (horadamCube a b (n + 2)).Adj (ψ p₀).1 (ψ q₀).1 := ψ.map_adj_iff.mpr hpq
    have hstep := horadamDecompLevel_adj hadjG
    have hex : ∃ (p q : Fin k → Bool), (hypercubeGraph k).Adj p q ∧
        horadamDecompLevel (ψ q).1 = horadamDecompLevel (ψ p).1 + 1 := by
      rcases hstep with h | h | h
      · exact (hne_lvl h).elim
      · exact ⟨p₀, q₀, hpq, h.symm⟩
      · exact ⟨q₀, p₀, hpq.symm, h.symm⟩
    obtain ⟨p, q, hpq', hLq⟩ := hex
    obtain ⟨i, hq_eq⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hpq'
    let b₀ : Bool := p i
    let r : ℕ := horadamDecompLevel (ψ p).1
    refine ⟨i, b₀, r, ?_, fun w ↦ ?_⟩
    · rw [← hLq]
      exact horadamDecompLevel_lt (ψ q).1
    · have hprop : ∀ (m : ℕ) (u : Fin k → Bool),
          u i = b₀ →
          (Finset.univ.filter fun j : Fin k ↦ u j ≠ p j).card = m →
          horadamDecompLevel (ψ u).1 = r ∧
            horadamDecompLevel (ψ (Function.update u i (!b₀))).1 = r + 1 := by
        intro m
        induction m with
        | zero =>
          intro u hui hm
          have hempty : Finset.univ.filter (fun j : Fin k ↦ u j ≠ p j) = ∅ :=
            Finset.card_eq_zero.mp hm
          have hup : u = p := by
            ext j
            by_contra hne
            have hmem : j ∈ Finset.univ.filter (fun j : Fin k ↦ u j ≠ p j) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
            rw [hempty] at hmem
            exact Finset.notMem_empty j hmem
          subst hup
          refine ⟨rfl, ?_⟩
          simpa [b₀, ← hq_eq] using hLq
        | succ m ih =>
          intro u hui hm
          have hne_empty : (Finset.univ.filter fun j : Fin k ↦ u j ≠ p j).Nonempty :=
            Finset.card_pos.mp (by omega)
          obtain ⟨j, hj⟩ := hne_empty
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hji : j ≠ i := by
            intro h
            subst h
            exact hj hui
          let u' : Fin k → Bool := Function.update u j (p j)
          have hu'i : u' i = b₀ := by simp [u', hji.symm, hui]
          have hfilt : (Finset.univ.filter fun s : Fin k ↦ u' s ≠ p s) =
              (Finset.univ.filter fun s : Fin k ↦ u s ≠ p s).erase j := by
            ext s
            by_cases hs : s = j
            · subst hs; simp [u']
            · simp [u', hs]
          have hj_mem : j ∈ Finset.univ.filter fun s : Fin k ↦ u s ≠ p s :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
          have hcard : (Finset.univ.filter fun s : Fin k ↦ u' s ≠ p s).card = m := by
            rw [hfilt, Finset.card_erase_of_mem hj_mem, hm]
            simp
          obtain ⟨ih1, ih2⟩ := ih u' hu'i hcard
          let v' : Fin k → Bool := Function.update u' i (!b₀)
          let v : Fin k → Bool := Function.update u i (!b₀)
          have h_u'v' : (hypercubeGraph k).Adj u' v' :=
            adj_hypercubeGraph_update u' i (by rw [hu'i]; exact Bool.not_ne_self b₀)
          have h_u'u : (hypercubeGraph k).Adj u' u := by
            have hu_eq : u = Function.update u' j (u j) := by
              ext s
              by_cases hs : s = j
              · subst hs; simp
              · simp [u', hs]
            rw [hu_eq]
            refine adj_hypercubeGraph_update u' j ?_
            simpa [u'] using hj
          have h_v'v : (hypercubeGraph k).Adj v' v := by
            have hv_eq : v = Function.update v' j (u j) := by
              ext s
              by_cases hsj : s = j
              · subst hsj; simp [v, v', hji]
              · by_cases hsi : s = i
                · subst hsi; simp [v, v', hji.symm]
                · simp [v, v', u', hsj, hsi]
            rw [hv_eq]
            refine adj_hypercubeGraph_update v' j ?_
            simpa [v', u', hji] using hj
          have h_uv : (hypercubeGraph k).Adj u v :=
            adj_hypercubeGraph_update u i (by rw [hui]; exact Bool.not_ne_self b₀)
          have hne_v'u : (ψ v').1 ≠ (ψ u).1 := by
            intro h
            have heq := congrFun (ψ.injective (Subtype.ext h)) i
            simp [v', hui] at heq
          have hne_u'v : (ψ u').1 ≠ (ψ v).1 := by
            intro h
            have heq := congrFun (ψ.injective (Subtype.ext h)) i
            simp [v, hu'i] at heq
          exact four_cycle_level_propagate
            (ψ.map_adj_iff.mpr h_u'v')
            (ψ.map_adj_iff.mpr h_u'u)
            (ψ.map_adj_iff.mpr h_v'v)
            (ψ.map_adj_iff.mpr h_uv)
            hne_v'u hne_u'v ih1 ih2
      by_cases hwi : w i = b₀
      · refine ⟨fun _ ↦ (hprop _ w hwi rfl).1, fun hfalse ↦ ?_⟩
        exfalso
        rw [hwi] at hfalse
        exact Bool.not_ne_self b₀ hfalse.symm
      · have hw_not : w i = !b₀ := by cases h1 : w i <;> cases h2 : b₀ <;> simp_all
        let u : Fin k → Bool := Function.update w i b₀
        have hui : u i = b₀ := by simp [u]
        have hw_upd : w = Function.update u i (!b₀) := by
          ext s
          by_cases hs : s = i
          · subst hs; simp [hw_not]
          · simp [u, hs]
        refine ⟨fun htrue ↦ (hwi htrue).elim, fun _ ↦ ?_⟩
        rw [hw_upd]
        exact (hprop _ u hui rfl).2

/-! ### 3. Induced subhypercube decomposition and Theorem 11 -/

private noncomputable def isoInduceImage {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : H ↪g G) (T : Set W) : H.induce T ≃g G.induce (e '' T) where
  toFun x := ⟨e x.1, x.1, x.2, rfl⟩
  invFun y := ⟨Classical.choose y.2, (Classical.choose_spec y.2).1⟩
  left_inv x := by
    apply Subtype.ext
    apply e.inj'
    exact (Classical.choose_spec (⟨x.1, x.2, rfl⟩ : e x.1 ∈ e '' T)).2
  right_inv y := Subtype.ext (Classical.choose_spec y.2).2
  map_rel_iff' {x y} := by
    change G.Adj (e x.1) (e y.1) ↔ H.Adj x.1 y.1
    exact e.map_rel_iff

private lemma isInducedHypercube_image_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : H ↪g G) {k : ℕ} {T : Set W} :
    G.IsInducedHypercube k (e '' T) ↔ H.IsInducedHypercube k T := by
  rw [isInducedHypercube_iff, isInducedHypercube_iff]
  exact ⟨fun ⟨φ⟩ ↦ ⟨(isoInduceImage e T).trans φ⟩,
    fun ⟨φ⟩ ↦ ⟨(isoInduceImage e T).symm.trans φ⟩⟩

private def horadamConsLastEmb {a b n : ℕ} (ha : 1 ≤ a) :
    horadamCube a b n ↪g horadamCube a b (n + 1) where
  toFun w := horadamVertexConsSingle (Nat.sub_lt ha zero_lt_one) w
  inj' u v h := by
    apply Subtype.ext
    ext i
    have hi := congrArg (fun x : HoradamVertex a b (n + 1) ↦ x.1 i.succ) h
    simpa only [horadamVertexConsSingle_apply, Fin.cons_succ] using hi
  map_rel_iff' {u v} := by
    change (horadamCube a b (n + 1)).Adj (horadamVertexConsSingle (Nat.sub_lt ha zero_lt_one) u)
        (horadamVertexConsSingle (Nat.sub_lt ha zero_lt_one) v) ↔
      (horadamCube a b n).Adj u v
    simp only [horadamCube_adj, horadamVertexConsSingle_apply]
    constructor
    · rintro ⟨i, hi, hj⟩
      cases i using Fin.cases with
      | zero => simp at hi
      | succ k =>
        refine ⟨k, by simpa using hi, fun j hne ↦ ?_⟩
        simpa using hj j.succ (Fin.succ_injective _ |>.ne hne)
    · rintro ⟨k, hk, hj⟩
      refine ⟨k.succ, by simpa using hk, fun j hne ↦ ?_⟩
      cases j using Fin.cases with
      | zero => simp
      | succ m => simpa using hj m fun h ↦ hne (congrArg Fin.succ h)

private lemma hypercubeGraph_adj_snoc_iff {m : ℕ} (u v : Fin m → Bool) (b₁ b₂ : Bool) :
    (hypercubeGraph (m + 1)).Adj (Fin.snoc (α := fun _ ↦ Bool) u b₁)
        (Fin.snoc (α := fun _ ↦ Bool) v b₂) ↔
      (b₁ = b₂ ∧ (hypercubeGraph m).Adj u v) ∨ (b₁ ≠ b₂ ∧ u = v) := by
  simp only [hypercubeGraph_adj]
  constructor
  · rintro ⟨i, hi, hj⟩
    cases i using Fin.lastCases with
    | last =>
      right
      refine ⟨by simpa using hi, funext fun k ↦ ?_⟩
      simpa using hj k.castSucc (Fin.castSucc_lt_last k).ne
    | cast k =>
      left
      refine ⟨by simpa using hj (Fin.last m) (Fin.castSucc_lt_last k).ne.symm, k,
        by simpa using hi, fun j hne ↦ ?_⟩
      simpa using hj j.castSucc (Fin.castSucc_injective _ |>.ne hne)
  · rintro (⟨hb, k, hk, hj⟩ | ⟨hb, rfl⟩)
    · refine ⟨k.castSucc, by simpa using hk, fun j hne ↦ ?_⟩
      cases j using Fin.lastCases with
      | last => simpa using hb
      | cast s => simpa using hj s fun h ↦ hne (congrArg Fin.castSucc h)
    · refine ⟨Fin.last m, by simpa using hb, fun j hne ↦ ?_⟩
      cases j using Fin.lastCases with
      | last => exact (hne rfl).elim
      | cast s => simp

private lemma isInducedHypercube_double {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f₀ f₁ : H ↪g G) (hdisj : ∀ u v, f₀ u ≠ f₁ v)
    (hcross : ∀ u v, G.Adj (f₀ u) (f₁ v) ↔ u = v)
    {m : ℕ} {T : Set W} (hT : H.IsInducedHypercube m T) :
    G.IsInducedHypercube (m + 1) (f₀ '' T ∪ f₁ '' T) := by
  classical
  obtain ⟨φ⟩ := isInducedHypercube_iff.mp hT
  let ψ := φ.symm
  let toFun : (Fin (m + 1) → Bool) → ↥(f₀ '' T ∪ f₁ '' T) := fun w ↦
    let t := ψ (Fin.init w)
    if w (Fin.last m) then ⟨f₁ t.1, Or.inr ⟨t.1, t.2, rfl⟩⟩
    else ⟨f₀ t.1, Or.inl ⟨t.1, t.2, rfl⟩⟩
  let invFun : ↥(f₀ '' T ∪ f₁ '' T) → (Fin (m + 1) → Bool) := fun y ↦
    if hy : y.1 ∈ f₀ '' T then
      Fin.snoc (α := fun _ ↦ Bool) (φ ⟨Classical.choose hy, (Classical.choose_spec hy).1⟩) false
    else
      have hy1 : y.1 ∈ f₁ '' T := y.2.resolve_left hy
      Fin.snoc (α := fun _ ↦ Bool) (φ ⟨Classical.choose hy1, (Classical.choose_spec hy1).1⟩) true
  have hleft : Function.LeftInverse invFun toFun := fun w ↦ by
    set t := ψ (Fin.init w)
    by_cases hlast : w (Fin.last m) = true
    · have hto : toFun w = ⟨f₁ t.1, Or.inr ⟨t.1, t.2, rfl⟩⟩ := by
        dsimp only [toFun, t]; simp only [hlast, ↓reduceIte]
      rw [hto]
      dsimp only [invFun]
      split_ifs with h
      · exfalso; obtain ⟨u, _, hu⟩ := h; exact hdisj u t.1 hu
      · have hy_or : f₁ t.1 ∈ f₀ '' T ∪ f₁ '' T := Or.inr ⟨t.1, t.2, rfl⟩
        have hch : (⟨Classical.choose (hy_or.resolve_left h),
            (Classical.choose_spec (hy_or.resolve_left h)).1⟩ : ↥T) = t :=
          Subtype.ext (f₁.inj' (Classical.choose_spec (hy_or.resolve_left h)).2)
        rw [hch, φ.apply_symm_apply]
        simpa [hlast] using Fin.snoc_init_self w
    · have hfalse : w (Fin.last m) = false := Bool.eq_false_iff.mpr hlast
      have hto : toFun w = ⟨f₀ t.1, Or.inl ⟨t.1, t.2, rfl⟩⟩ := by
        dsimp only [toFun, t]; simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      rw [hto]
      dsimp only [invFun]
      split_ifs with h
      · have hch : (⟨Classical.choose h, (Classical.choose_spec h).1⟩ : ↥T) = t :=
          Subtype.ext (f₀.inj' (Classical.choose_spec h).2)
        rw [hch, φ.apply_symm_apply]
        simpa [hfalse] using Fin.snoc_init_self w
      · exfalso; exact h ⟨t.1, t.2, rfl⟩
  have hright : Function.RightInverse invFun toFun := fun y ↦ by
    dsimp only [invFun]
    split_ifs with hy
    · dsimp only [toFun]
      simp only [Fin.init_snoc, Fin.snoc_last, Bool.false_eq_true, ↓reduceIte]
      apply Subtype.ext
      dsimp only [ψ]
      rw [φ.symm_apply_apply]
      exact (Classical.choose_spec hy).2
    · dsimp only [toFun]
      simp only [Fin.init_snoc, Fin.snoc_last, ↓reduceIte]
      apply Subtype.ext
      dsimp only [ψ]
      rw [φ.symm_apply_apply]
      exact (Classical.choose_spec (y.2.resolve_left hy)).2
  let iso : hypercubeGraph (m + 1) ≃g G.induce (f₀ '' T ∪ f₁ '' T) :=
    { toEquiv := ⟨toFun, invFun, hleft, hright⟩
      map_rel_iff' := by
        intro x y
        change (G.induce (f₀ '' T ∪ f₁ '' T)).Adj (toFun x) (toFun y) ↔
          (hypercubeGraph (m + 1)).Adj x y
        have hx := (Fin.snoc_init_self x).symm
        have hy := (Fin.snoc_init_self y).symm
        conv_rhs => rw [hx, hy]
        rw [hypercubeGraph_adj_snoc_iff]
        dsimp only [toFun]
        cases hx' : x (Fin.last m) <;> cases hy' : y (Fin.last m)
        · simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, false_and,
            true_and, or_false]
          change G.Adj (f₀ (ψ (Fin.init x)).1) (f₀ (ψ (Fin.init y)).1) ↔
            (hypercubeGraph m).Adj (Fin.init x) (Fin.init y)
          rw [f₀.map_adj_iff, ← ψ.map_adj_iff]
          rfl
        · simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, not_false_eq_true, true_and,
            false_and, false_or]
          change G.Adj (f₀ (ψ (Fin.init x)).1) (f₁ (ψ (Fin.init y)).1) ↔ Fin.init x = Fin.init y
          rw [hcross, Subtype.coe_inj, ψ.injective.eq_iff]
        · simp only [Bool.true_eq_false, ↓reduceIte, ne_eq, not_false_eq_true, true_and,
            false_and, false_or]
          change G.Adj (f₁ (ψ (Fin.init x)).1) (f₀ (ψ (Fin.init y)).1) ↔ Fin.init x = Fin.init y
          rw [G.adj_comm, hcross, Subtype.coe_inj, ψ.injective.eq_iff, eq_comm]
        · simp only [↓reduceIte, ne_eq, not_true_eq_false, false_and, true_and, or_false]
          change G.Adj (f₁ (ψ (Fin.init x)).1) (f₁ (ψ (Fin.init y)).1) ↔
            (hypercubeGraph m).Adj (Fin.init x) (Fin.init y)
          rw [f₁.map_adj_iff, ← ψ.map_adj_iff]
          rfl }
  exact isInducedHypercube_iff.mpr ⟨iso.symm⟩

private lemma hypercube_slice_iso {V : Type*} {G : SimpleGraph V} {m : ℕ}
    {S S' : Set V} (ψ : hypercubeGraph (m + 1) ≃g G.induce S)
    (i : Fin (m + 1)) (b : Bool)
    (hiff : ∀ v : ↥S, v.1 ∈ S' ↔ (ψ.symm v) i = b)
    (hsub : S' ⊆ S) :
    G.IsInducedHypercube m S' := by
  let toFun : (Fin m → Bool) → ↥S' := fun p ↦
    let v := ψ (i.insertNth b p)
    ⟨v.1, (hiff v).mpr (by rw [ψ.symm_apply_apply, Fin.insertNth_apply_same])⟩
  let invFun : ↥S' → (Fin m → Bool) := fun v ↦
    fun j ↦ (ψ.symm ⟨v.1, hsub v.2⟩) (i.succAbove j)
  have hleft : Function.LeftInverse invFun toFun := fun p ↦ by
    ext j
    simp only [toFun, invFun, ψ.symm_apply_apply, Fin.insertNth_apply_succAbove]
  have hright : Function.RightInverse invFun toFun := fun v ↦ by
    apply Subtype.ext
    dsimp only [toFun, invFun]
    have hvi : (ψ.symm ⟨v.1, hsub v.2⟩) i = b := (hiff ⟨v.1, hsub v.2⟩).mp v.2
    have heq : i.insertNth b (fun j ↦ ψ.symm ⟨v.1, hsub v.2⟩ (i.succAbove j)) =
        ψ.symm ⟨v.1, hsub v.2⟩ := by
      ext s
      by_cases hs : s = i
      · subst hs; simp [hvi]
      · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hs
        simp [Fin.insertNth_apply_succAbove]
    rw [heq]
    exact congrArg Subtype.val (ψ.apply_symm_apply ⟨v.1, hsub v.2⟩)
  let iso : hypercubeGraph m ≃g G.induce S' :=
    { toEquiv := ⟨toFun, invFun, hleft, hright⟩
      map_rel_iff' := by
        intro p q
        change (G.induce S).Adj (ψ (i.insertNth b p)) (ψ (i.insertNth b q)) ↔
          (hypercubeGraph m).Adj p q
        rw [ψ.map_adj_iff]
        simp only [hypercubeGraph_adj, ne_eq]
        constructor
        · rintro ⟨s, hne, heq⟩
          by_cases hs : s = i
          · subst hs; simp at hne
          · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hs
            refine ⟨t, by simpa [Fin.insertNth_apply_succAbove] using hne, fun j hj ↦ ?_⟩
            simpa [Fin.insertNth_apply_succAbove] using
              heq (i.succAbove j) (Fin.succAbove_right_injective.ne hj)
        · rintro ⟨j, hne, heq⟩
          refine ⟨i.succAbove j, by simpa [Fin.insertNth_apply_succAbove] using hne, fun s hs ↦ ?_⟩
          by_cases hsi : s = i
          · subst hsi; simp
          · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hsi
            simp only [Fin.insertNth_apply_succAbove]
            exact heq t fun h ↦ hs (congrArg i.succAbove h) }
  exact isInducedHypercube_iff.mpr ⟨iso.symm⟩

private lemma partner_image_eq {a b n r₀ r₁ : ℕ} (hne : r₀ ≠ r₁) {W : Type*}
    (g₀ g₁ : W → HoradamVertex a b (n + 2))
    (hadj : ∀ t, (horadamCube a b (n + 2)).Adj (g₀ t) (g₁ t) ∧
      horadamDecompLevel (g₀ t) = r₀ ∧ horadamDecompLevel (g₁ t) = r₁)
    {S₀ S₁ : Set (HoradamVertex a b (n + 2))}
    (hL1 : ∀ v ∈ S₁, horadamDecompLevel v = r₁)
    (hmate0 : ∀ u ∈ S₀, ∃ v ∈ S₁, (horadamCube a b (n + 2)).Adj u v)
    (hmate1 : ∀ v ∈ S₁, ∃ u ∈ S₀, (horadamCube a b (n + 2)).Adj u v)
    {T : Set W} (hS0 : S₀ = g₀ '' T) : S₁ = g₁ '' T := by
  ext v
  constructor
  · intro hv
    obtain ⟨u, hu, huv⟩ := hmate1 v hv
    rw [hS0] at hu
    rcases hu with ⟨t, ht, rfl⟩
    have hv_eq := horadamDecompLevel_adj_unique_of_ne huv (hadj t).1
      ((hL1 v hv).trans (hadj t).2.2.symm) (by rw [hL1 v hv, (hadj t).2.1]; exact hne.symm)
    exact ⟨t, ht, hv_eq.symm⟩
  · rintro ⟨t, ht, rfl⟩
    have hu : g₀ t ∈ S₀ := hS0 ▸ ⟨t, ht, rfl⟩
    obtain ⟨v, hv, huv⟩ := hmate0 (g₀ t) hu
    have hv_eq := horadamDecompLevel_adj_unique_of_ne huv (hadj t).1
      ((hL1 v hv).trans (hadj t).2.2.symm) (by rw [hL1 v hv, (hadj t).2.1]; exact hne.symm)
    rwa [← hv_eq]

private lemma horadamHeadSingleEmb_eq_iff {a b n : ℕ} {x₁ x₂ : Fin a}
    {w₁ w₂ : HoradamVertex a b (n + 1)} :
    horadamHeadSingleEmb x₁ w₁ = horadamHeadSingleEmb x₂ w₂ ↔ x₁ = x₂ ∧ w₁ = w₂ := by
  constructor
  · intro h
    have h' := congrArg (horadamVertexDecompEquiv a b n) h
    simp only [horadamHeadSingleEmb_apply, horadamVertexDecompEquiv_apply_consSingle] at h'
    exact Prod.ext_iff.mp (Sum.inl.inj h')
  · rintro ⟨rfl, rfl⟩
    rfl

private lemma horadamHeadPairEmb_eq_iff {a b n : ℕ} {y₁ y₂ : Fin b}
    {w₁ w₂ : HoradamVertex a b n} :
    horadamHeadPairEmb y₁ w₁ = horadamHeadPairEmb y₂ w₂ ↔ y₁ = y₂ ∧ w₁ = w₂ := by
  constructor
  · intro h
    have h' := congrArg (horadamVertexDecompEquiv a b n) h
    simp only [horadamHeadPairEmb_apply, horadamVertexDecompEquiv_apply_consPair] at h'
    have hp := Prod.ext_iff.mp (Sum.inr.inj h')
    refine ⟨Fin.ext ?_, hp.2⟩
    have hv := congrArg Fin.val hp.1
    dsimp only at hv
    omega
  · rintro ⟨rfl, rfl⟩
    rfl

private lemma mem_range_horadamHeadSingleEmb_of_level_lt {a b n : ℕ}
    {v : HoradamVertex a b (n + 2)} {r : ℕ} (hr : r < a) (hL : horadamDecompLevel v = r) :
    ∃ w : HoradamVertex a b (n + 1),
      horadamHeadSingleEmb ⟨a - 1 - r, by omega⟩ w = v := by
  set e := horadamVertexDecompEquiv a b n
  rcases h : e v with ⟨x, w⟩ | ⟨y, w⟩
  · have hlv := horadamDecompLevel_eq_inl h
    have hxa : x.val < a := x.isLt
    have hx : (⟨a - 1 - r, by omega⟩ : Fin a) = x := Fin.ext (by dsimp only; omega)
    refine ⟨w, ?_⟩
    rw [hx]
    apply e.injective
    simp only [e, horadamHeadSingleEmb_apply, horadamVertexDecompEquiv_apply_consSingle, h]
  · have hlv := horadamDecompLevel_eq_inr h
    omega

private lemma mem_range_horadamHeadPairEmb_of_le_level {a b n : ℕ}
    {v : HoradamVertex a b (n + 2)} {r : ℕ} (har : a ≤ r) (hrb : r < a + b)
    (hL : horadamDecompLevel v = r) :
    ∃ w : HoradamVertex a b n,
      horadamHeadPairEmb ⟨r - a, by omega⟩ w = v := by
  set e := horadamVertexDecompEquiv a b n
  rcases h : e v with ⟨x, w⟩ | ⟨y, w⟩
  · have hlv := horadamDecompLevel_eq_inl h
    omega
  · have hlv := horadamDecompLevel_eq_inr h
    have hyb : y.val < b := y.isLt
    have hy : (⟨r - a, by omega⟩ : Fin b) = y := Fin.ext (by dsimp only; omega)
    refine ⟨w, ?_⟩
    rw [hy]
    apply e.injective
    simp only [e, horadamHeadPairEmb_apply, horadamVertexDecompEquiv_apply_consPair, h]
    exact congrArg Sum.inr (Prod.ext (Fin.ext (by dsimp only; omega)) rfl)

private lemma horadamCubeCoeff_succ_add_two {a : ℕ} (ha : 1 ≤ a) (b n m : ℕ) :
    (horadamCube a b (n + 2)).inducedCubeCount (m + 1) =
      a * (horadamCube a b (n + 1)).inducedCubeCount (m + 1) +
        b * (horadamCube a b n).inducedCubeCount (m + 1) +
        ((a - 1) * (horadamCube a b (n + 1)).inducedCubeCount m +
          b * (horadamCube a b n).inducedCubeCount m) := by
  classical
  let G := horadamCube a b (n + 2)
  let H₁ := horadamCube a b (n + 1)
  let H₀ := horadamCube a b n
  let CS := fun m' ↦ {S : Set (HoradamVertex a b (n + 2)) // G.IsInducedHypercube m' S}
  let CS₁ := fun m' ↦ {T : Set (HoradamVertex a b (n + 1)) // H₁.IsInducedHypercube m' T}
  let CS₀ := fun m' ↦ {T : Set (HoradamVertex a b n) // H₀.IsInducedHypercube m' T}
  let singleEmb : Fin a → H₁ ↪g G := horadamHeadSingleEmb (a := a) (b := b) (n := n)
  let pairEmb : Fin b → H₀ ↪g G := horadamHeadPairEmb (a := a) (b := b) (n := n)
  let pairBridge : Fin b → H₀ ↪g G := fun l ↦
    if hl : l.val = 0 then (singleEmb ⟨0, ha⟩).comp (horadamConsLastEmb ha)
    else pairEmb ⟨l.val - 1, by omega⟩
  have hsingle_disj : ∀ (i : Fin (a - 1)) u v,
      singleEmb ⟨i.val + 1, by omega⟩ u ≠ singleEmb ⟨i.val, by omega⟩ v := by
    intro i u v h
    have hval := congrArg Fin.val (horadamHeadSingleEmb_eq_iff.mp h).1
    dsimp only at hval
    omega
  have hsingle_cross : ∀ (i : Fin (a - 1)) u v,
      G.Adj (singleEmb ⟨i.val + 1, by omega⟩ u) (singleEmb ⟨i.val, by omega⟩ v) ↔ u = v := by
    intro i u v
    have hp1 : singleEmb ⟨i.val + 1, by omega⟩ u =
        horadamHeadSingleProdEmb a b n (⟨i.val + 1, by omega⟩, u) := by
      dsimp only [singleEmb]
      rw [horadamHeadSingleEmb_apply, horadamHeadSingleProdEmb_apply]
    have hp2 : singleEmb ⟨i.val, by omega⟩ v =
        horadamHeadSingleProdEmb a b n (⟨i.val, by omega⟩, v) := by
      dsimp only [singleEmb]
      rw [horadamHeadSingleEmb_apply, horadamHeadSingleProdEmb_apply]
    dsimp only [G]
    rw [hp1, hp2, (horadamHeadSingleProdEmb a b n).map_rel_iff, boxProd_adj, pathGraph_adj]
    dsimp only
    constructor
    · rintro (⟨_, hu⟩ | ⟨_, hxy⟩)
      · exact hu
      · have hval : i.val + 1 = i.val := congrArg Fin.val hxy
        omega
    · rintro rfl
      left; exact ⟨Or.inr (by omega), rfl⟩
  have hpair_disj : ∀ (l : Fin b) u v, pairBridge l u ≠ pairEmb l v := by
    intro l u v h
    dsimp only [pairBridge] at h
    split_ifs at h with hl
    · change horadamHeadSingleEmb ⟨0, ha⟩ (horadamConsLastEmb ha u) =
        horadamHeadPairEmb l v at h
      have hc := congrArg (horadamVertexDecompEquiv a b n) h
      rw [horadamHeadSingleEmb_apply, horadamHeadPairEmb_apply,
        horadamVertexDecompEquiv_apply_consSingle,
        horadamVertexDecompEquiv_apply_consPair] at hc
      cases hc
    · have hval := congrArg Fin.val (horadamHeadPairEmb_eq_iff.mp h).1
      dsimp only at hval
      omega
  have hpair_cross : ∀ (l : Fin b) u v, G.Adj (pairBridge l u) (pairEmb l v) ↔ u = v := by
    intro l u v
    dsimp only [pairBridge, pairEmb]
    split_ifs with hl
    · change (horadamCube a b (n + 2)).Adj
        (horadamHeadSingleEmb (⟨0, ha⟩ : Fin a) (horadamConsLastEmb ha u))
        (horadamHeadPairEmb l v) ↔ u = v
      rw [horadamHeadSingleEmb_apply, horadamHeadPairEmb_apply]
      change (horadamCube a b (n + 2)).Adj
        (horadamVertexConsSingle (⟨0, ha⟩ : Fin a).isLt
          (horadamVertexConsSingle (Nat.sub_lt ha zero_lt_one) u))
        (horadamVertexConsPair (Nat.le_add_right a l.val)
          (Nat.add_lt_add_left l.isLt a) v) ↔ u = v
      have hb1 : 1 ≤ b := Nat.lt_of_le_of_lt (Nat.zero_le l.val) l.isLt
      have hl0 : l = ⟨0, hb1⟩ := Fin.ext hl
      rw [horadamCube_consSingle_adj_consPair_iff ha hb1]
      constructor
      · rintro ⟨_, _, hw⟩; exact (horadamConsLastEmb ha).inj' hw
      · rintro rfl; exact ⟨rfl, hl0, rfl⟩
    · have hp1 : horadamHeadPairEmb (a := a) (b := b) (n := n) ⟨l.val - 1, by omega⟩ u =
          horadamHeadPairProdEmb a b n (⟨l.val - 1, by omega⟩, u) := by
        rw [horadamHeadPairEmb_apply, horadamHeadPairProdEmb_apply]
      have hp2 : horadamHeadPairEmb (a := a) (b := b) (n := n) l v =
          horadamHeadPairProdEmb a b n (l, v) := by
        rw [horadamHeadPairEmb_apply, horadamHeadPairProdEmb_apply]
      dsimp only [G]
      rw [hp1, hp2, (horadamHeadPairProdEmb a b n).map_rel_iff, boxProd_adj, pathGraph_adj]
      dsimp only
      constructor
      · rintro (⟨_, hu⟩ | ⟨_, hxy⟩)
        · exact hu
        · have hval : l.val - 1 = l.val := congrArg Fin.val hxy
          have hl_ne : l.val ≠ 0 := hl
          omega
      · rintro rfl
        left; exact ⟨Or.inl (by omega), rfl⟩
  let Dom :=
    ((Fin a × CS₁ (m + 1)) ⊕ (Fin b × CS₀ (m + 1))) ⊕
      ((Fin (a - 1) × CS₁ m) ⊕ (Fin b × CS₀ m))
  let fromDecomp : Dom → CS (m + 1)
    | Sum.inl (Sum.inl (x, T)) =>
      ⟨singleEmb x '' T.1, (isInducedHypercube_image_iff _).mpr T.2⟩
    | Sum.inl (Sum.inr (y, T)) =>
      ⟨pairEmb y '' T.1, (isInducedHypercube_image_iff _).mpr T.2⟩
    | Sum.inr (Sum.inl (i, T)) =>
      ⟨singleEmb ⟨i.val + 1, by omega⟩ '' T.1 ∪ singleEmb ⟨i.val, by omega⟩ '' T.1,
        isInducedHypercube_double _ _ (hsingle_disj i) (hsingle_cross i) T.2⟩
    | Sum.inr (Sum.inr (l, T)) =>
      ⟨pairBridge l '' T.1 ∪ pairEmb l '' T.1,
        isInducedHypercube_double _ _ (hpair_disj l) (hpair_cross l) T.2⟩
  have hsingle_lvl : ∀ (x : Fin a) w,
      horadamDecompLevel (singleEmb x w) = a - 1 - x.val := fun x w ↦ by
    change horadamDecompLevel (horadamHeadSingleEmb x w) = a - 1 - x.val
    rw [horadamHeadSingleEmb_apply, horadamDecompLevel_consSingle x.isLt w]
  have hpair_lvl : ∀ (y : Fin b) w,
      horadamDecompLevel (pairEmb y w) = a + y.val := fun y w ↦ by
    change horadamDecompLevel (horadamHeadPairEmb y w) = a + y.val
    rw [horadamHeadPairEmb_apply, horadamDecompLevel_consPair]
  have hbridge_lvl : ∀ (l : Fin b) w,
      horadamDecompLevel (pairBridge l w) = a + l.val - 1 := fun l w ↦ by
    dsimp only [pairBridge]
    split_ifs with hl
    · change horadamDecompLevel
        (horadamHeadSingleEmb ⟨0, ha⟩ (horadamVertexConsSingle (Nat.sub_lt ha zero_lt_one) w)) =
        a + l.val - 1
      rw [horadamHeadSingleEmb_apply, horadamDecompLevel_consSingle]
      dsimp only
      omega
    · rw [hpair_lvl]; dsimp only; omega
  let tag : Dom → Bool × ℕ
    | Sum.inl (Sum.inl (x, _)) => (false, a - 1 - x.val)
    | Sum.inl (Sum.inr (y, _)) => (false, a + y.val)
    | Sum.inr (Sum.inl (i, _)) => (true, a - 2 - i.val)
    | Sum.inr (Sum.inr (l, _)) => (true, a + l.val - 1)
  have htag_spec : ∀ d : Dom,
      if (tag d).1 then
        (∃ v ∈ (fromDecomp d).1, horadamDecompLevel v = (tag d).2) ∧
        (∃ v ∈ (fromDecomp d).1, horadamDecompLevel v = (tag d).2 + 1) ∧
        (∀ v ∈ (fromDecomp d).1,
          horadamDecompLevel v = (tag d).2 ∨ horadamDecompLevel v = (tag d).2 + 1)
      else
        (fromDecomp d).1.Nonempty ∧
        (∀ v ∈ (fromDecomp d).1, horadamDecompLevel v = (tag d).2) := by
    rintro ((⟨x, T⟩ | ⟨y, T⟩) | (⟨i, T⟩ | ⟨l, T⟩))
    · obtain ⟨w, hw⟩ := T.2.nonempty
      refine ⟨⟨_, ⟨w, hw, rfl⟩⟩, ?_⟩
      rintro v ⟨u, _, rfl⟩; exact hsingle_lvl x u
    · obtain ⟨w, hw⟩ := T.2.nonempty
      refine ⟨⟨_, ⟨w, hw, rfl⟩⟩, ?_⟩
      rintro v ⟨u, _, rfl⟩; exact hpair_lvl y u
    · obtain ⟨w, hw⟩ := T.2.nonempty
      refine ⟨⟨_, Or.inl ⟨w, hw, rfl⟩, by rw [hsingle_lvl]; dsimp only [tag]; omega⟩,
        ⟨_, Or.inr ⟨w, hw, rfl⟩, by rw [hsingle_lvl]; dsimp only [tag]; omega⟩, ?_⟩
      rintro v (⟨u, _, rfl⟩ | ⟨u, _, rfl⟩)
      · left; rw [hsingle_lvl]; dsimp only [tag]; omega
      · right; rw [hsingle_lvl]; dsimp only [tag]; omega
    · obtain ⟨w, hw⟩ := T.2.nonempty
      refine ⟨⟨_, Or.inl ⟨w, hw, rfl⟩, by rw [hbridge_lvl]⟩,
        ⟨_, Or.inr ⟨w, hw, rfl⟩, by rw [hpair_lvl]; dsimp only [tag]; omega⟩, ?_⟩
      rintro v (⟨u, _, rfl⟩ | ⟨u, _, rfl⟩)
      · left; rw [hbridge_lvl]
      · right; rw [hpair_lvl]; dsimp only [tag]; omega
  have htag_eq : ∀ {d₁ d₂ : Dom}, (fromDecomp d₁).1 = (fromDecomp d₂).1 → tag d₁ = tag d₂ := by
    intro d₁ d₂ hS
    have h1 := htag_spec d₁
    have h2 := htag_spec d₂
    rw [hS] at h1
    cases hb1 : (tag d₁).1 <;> cases hb2 : (tag d₂).1 <;>
      simp only [hb1, hb2, ↓reduceIte] at h1 h2
    · obtain ⟨⟨v, hv⟩, ha1⟩ := h1
      have ha2 := h2.2 v hv
      exact Prod.ext (hb1.trans hb2.symm) (by have := ha1 v hv; omega)
    · obtain ⟨⟨v₁, hv₁, hl1⟩, ⟨v₂, hv₂, hl2⟩, _⟩ := h2
      have h1a := h1.2 v₁ hv₁
      have h1b := h1.2 v₂ hv₂
      omega
    · obtain ⟨⟨v₁, hv₁, hl1⟩, ⟨v₂, hv₂, hl2⟩, _⟩ := h1
      have h2a := h2.2 v₁ hv₁
      have h2b := h2.2 v₂ hv₂
      omega
    · obtain ⟨⟨v₁, hv₁, hl1⟩, ⟨v₂, hv₂, hl2⟩, _⟩ := h1
      have h2a := h2.2.2 v₁ hv₁
      have h2b := h2.2.2 v₂ hv₂
      exact Prod.ext (hb1.trans hb2.symm) (by omega)
  have hinj : Function.Injective fromDecomp := by
    intro d₁ d₂ hd
    have hS : (fromDecomp d₁).1 = (fromDecomp d₂).1 := congrArg Subtype.val hd
    have htag := htag_eq hS
    rcases d₁ with (⟨x₁, T₁⟩ | ⟨y₁, T₁⟩) | (⟨i₁, T₁⟩ | ⟨l₁, T₁⟩) <;>
      rcases d₂ with (⟨x₂, T₂⟩ | ⟨y₂, T₂⟩) | (⟨i₂, T₂⟩ | ⟨l₂, T₂⟩) <;>
      simp only [tag, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, false_and,
        true_and] at htag
    · obtain ⟨rfl⟩ := Fin.ext (by omega : x₁.val = x₂.val)
      have hT := (Set.image_injective.mpr (singleEmb x₁).inj') hS
      exact congrArg (Sum.inl ∘ Sum.inl) (Prod.ext rfl (Subtype.ext hT))
    · exfalso; omega
    · exfalso; omega
    · obtain ⟨rfl⟩ := Fin.ext (by omega : y₁.val = y₂.val)
      have hT := (Set.image_injective.mpr (pairEmb y₁).inj') hS
      exact congrArg (Sum.inl ∘ Sum.inr) (Prod.ext rfl (Subtype.ext hT))
    · have hi12 : i₁ = i₂ := Fin.ext (by omega)
      subst hi12
      have hT : T₁.1 = T₂.1 := by
        ext u
        have hiff : ∀ (T : CS₁ m), u ∈ T.1 ↔ singleEmb ⟨i₁.val + 1, by omega⟩ u ∈
            singleEmb ⟨i₁.val + 1, by omega⟩ '' T.1 ∪
              singleEmb ⟨i₁.val, by omega⟩ '' T.1 := fun T ↦ by
          refine ⟨fun hu ↦ Or.inl ⟨u, hu, rfl⟩, ?_⟩
          rintro (⟨v, hv, hv_eq⟩ | ⟨v, hv, hv_eq⟩)
          · exact (singleEmb ⟨i₁.val + 1, by omega⟩).inj' hv_eq ▸ hv
          · exact ((hsingle_disj i₁ u v).symm hv_eq).elim
        dsimp only [fromDecomp] at hS
        rw [hiff T₁, hS, ← hiff T₂]
      exact congrArg (Sum.inr ∘ Sum.inl) (Prod.ext rfl (Subtype.ext hT))
    · exfalso; omega
    · exfalso; omega
    · have hl12 : l₁ = l₂ := Fin.ext (by omega)
      subst hl12
      have hT : T₁.1 = T₂.1 := by
        ext u
        have hiff : ∀ (T : CS₀ m), u ∈ T.1 ↔ pairEmb l₁ u ∈
            pairBridge l₁ '' T.1 ∪ pairEmb l₁ '' T.1 := fun T ↦ by
          refine ⟨fun hu ↦ Or.inr ⟨u, hu, rfl⟩, ?_⟩
          rintro (⟨v, hv, hv_eq⟩ | ⟨v, hv, hv_eq⟩)
          · exact (hpair_disj l₁ v u hv_eq).elim
          · exact (pairEmb l₁).inj' hv_eq ▸ hv
        dsimp only [fromDecomp] at hS
        rw [hiff T₁, hS, ← hiff T₂]
      exact congrArg (Sum.inr ∘ Sum.inr) (Prod.ext rfl (Subtype.ext hT))
  have hsurj : Function.Surjective fromDecomp := by
    rintro ⟨S, hS⟩
    obtain ⟨φ⟩ := isInducedHypercube_iff.mp hS
    let ψ := φ.symm
    rcases hypercube_level_dichotomy ψ with ⟨r, hr, hconst⟩ | ⟨i, b₀, r, hr, hsplit⟩
    · have hL_S : ∀ v ∈ S, horadamDecompLevel v = r := fun v hv ↦ by
        have hv_eq : v = (ψ (φ ⟨v, hv⟩)).1 := congrArg Subtype.val (φ.symm_apply_apply ⟨v, hv⟩).symm
        rw [hv_eq]; exact hconst _
      by_cases hra : r < a
      · let x : Fin a := ⟨a - 1 - r, by omega⟩
        let T : Set (HoradamVertex a b (n + 1)) := singleEmb x ⁻¹' S
        have hfS : singleEmb x '' T = S := by
          ext v
          simp only [T, Set.mem_image, Set.mem_preimage]
          refine ⟨by rintro ⟨w, hw, rfl⟩; exact hw, fun hv ↦ ?_⟩
          obtain ⟨w, hw⟩ := mem_range_horadamHeadSingleEmb_of_level_lt hra (hL_S v hv)
          exact ⟨w, hw.symm ▸ hv, hw⟩
        have hT : H₁.IsInducedHypercube (m + 1) T :=
          (isInducedHypercube_image_iff (singleEmb x)).mp (hfS ▸ hS)
        exact ⟨Sum.inl (Sum.inl (x, ⟨T, hT⟩)), Subtype.ext hfS⟩
      · have har : a ≤ r := by omega
        let y : Fin b := ⟨r - a, by omega⟩
        let T : Set (HoradamVertex a b n) := pairEmb y ⁻¹' S
        have hfS : pairEmb y '' T = S := by
          ext v
          simp only [T, Set.mem_image, Set.mem_preimage]
          refine ⟨by rintro ⟨w, hw, rfl⟩; exact hw, fun hv ↦ ?_⟩
          obtain ⟨w, hw⟩ := mem_range_horadamHeadPairEmb_of_le_level har hr (hL_S v hv)
          exact ⟨w, hw.symm ▸ hv, hw⟩
        have hT : H₀.IsInducedHypercube (m + 1) T :=
          (isInducedHypercube_image_iff (pairEmb y)).mp (hfS ▸ hS)
        exact ⟨Sum.inl (Sum.inr (y, ⟨T, hT⟩)), Subtype.ext hfS⟩
    · let S₀ : Set (HoradamVertex a b (n + 2)) := {v ∈ S | horadamDecompLevel v = r}
      let S₁ : Set (HoradamVertex a b (n + 2)) := {v ∈ S | horadamDecompLevel v = r + 1}
      have hS_eq : S = S₀ ∪ S₁ := by
        ext v
        refine ⟨fun hv ↦ ?_, by rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv⟩
        have hv_eq : v = (ψ (φ ⟨v, hv⟩)).1 :=
          congrArg Subtype.val (φ.symm_apply_apply ⟨v, hv⟩).symm
        cases Bool.eq_or_eq_not (φ ⟨v, hv⟩ i) b₀ with
        | inl h => left; exact ⟨hv, by rw [hv_eq]; exact (hsplit (φ ⟨v, hv⟩)).1 h⟩
        | inr h => right; exact ⟨hv, by rw [hv_eq]; exact (hsplit (φ ⟨v, hv⟩)).2 h⟩
      have hiff0 : ∀ v : ↥S, v.1 ∈ S₀ ↔ (ψ.symm v) i = b₀ := fun v ↦ by
        change (v.1 ∈ S ∧ horadamDecompLevel v.1 = r) ↔ φ v i = b₀
        have hv_eq : v.1 = (ψ (φ v)).1 := congrArg Subtype.val (φ.symm_apply_apply v).symm
        constructor
        · rintro ⟨_, hL⟩; by_contra hne
          have hnot : φ v i = !b₀ := by cases h1 : φ v i <;> cases h2 : b₀ <;> simp_all
          have hL' : horadamDecompLevel v.1 = r + 1 := by rw [hv_eq]; exact (hsplit (φ v)).2 hnot
          omega
        · intro h; exact ⟨v.2, by rw [hv_eq]; exact (hsplit (φ v)).1 h⟩
      have hiff1 : ∀ v : ↥S, v.1 ∈ S₁ ↔ (ψ.symm v) i = !b₀ := fun v ↦ by
        change (v.1 ∈ S ∧ horadamDecompLevel v.1 = r + 1) ↔ φ v i = !b₀
        have hv_eq : v.1 = (ψ (φ v)).1 := congrArg Subtype.val (φ.symm_apply_apply v).symm
        constructor
        · rintro ⟨_, hL⟩; by_contra hne
          have hbit : φ v i = b₀ := by cases h1 : φ v i <;> cases h2 : b₀ <;> simp_all
          have hL' : horadamDecompLevel v.1 = r := by rw [hv_eq]; exact (hsplit (φ v)).1 hbit
          omega
        · intro h; exact ⟨v.2, by rw [hv_eq]; exact (hsplit (φ v)).2 h⟩
      have hS0_cube : G.IsInducedHypercube m S₀ :=
        hypercube_slice_iso ψ i b₀ hiff0 fun _ h ↦ h.1
      have hS1_cube : G.IsInducedHypercube m S₁ :=
        hypercube_slice_iso ψ i (!b₀) hiff1 fun _ h ↦ h.1
      have hmate0 : ∀ u ∈ S₀, ∃ v ∈ S₁, G.Adj u v := fun u hu ↦ by
        let w := φ ⟨u, hu.1⟩
        let w' := Function.update w i (!b₀)
        have hwi : w i = b₀ := (hiff0 ⟨u, hu.1⟩).mp hu
        have hadj_q : (hypercubeGraph (m + 1)).Adj w w' :=
          adj_hypercubeGraph_update w i (by rw [hwi]; exact Bool.not_ne_self b₀)
        have hadj_G : G.Adj u (ψ w').1 := by
          simpa [w, ψ, φ.symm_apply_apply] using ψ.map_adj_iff.mpr hadj_q
        exact ⟨(ψ w').1, ⟨(ψ w').2, (hsplit w').2 (by simp [w'])⟩, hadj_G⟩
      have hmate1 : ∀ v ∈ S₁, ∃ u ∈ S₀, G.Adj u v := fun v hv ↦ by
        let w := φ ⟨v, hv.1⟩
        let w' := Function.update w i b₀
        have hvi : w i = !b₀ := (hiff1 ⟨v, hv.1⟩).mp hv
        have hadj_q : (hypercubeGraph (m + 1)).Adj w' w :=
          (adj_hypercubeGraph_update w i (by rw [hvi]; simp)).symm
        have hadj_G : G.Adj (ψ w').1 v := by
          simpa [w, ψ, φ.symm_apply_apply] using ψ.map_adj_iff.mpr hadj_q
        exact ⟨(ψ w').1, ⟨(ψ w').2, (hsplit w').1 (by simp [w'])⟩, hadj_G⟩
      by_cases hr1 : r + 1 < a
      · let idx : Fin (a - 1) := ⟨a - 2 - r, by omega⟩
        let f₀ := singleEmb ⟨idx.val + 1, by omega⟩
        let f₁ := singleEmb ⟨idx.val, by omega⟩
        let T : Set (HoradamVertex a b (n + 1)) := f₀ ⁻¹' S₀
        have hS0_img : S₀ = f₀ '' T := by
          ext u
          simp only [T, Set.mem_image, Set.mem_preimage]
          refine ⟨fun hu ↦ ?_, by rintro ⟨w, hw, rfl⟩; exact hw⟩
          obtain ⟨w, hw⟩ := mem_range_horadamHeadSingleEmb_of_level_lt (by omega) hu.2
          have hidx : (⟨idx.val + 1, by omega⟩ : Fin a) = ⟨a - 1 - r, by omega⟩ :=
            Fin.ext (by dsimp only [idx]; omega)
          rw [← hidx] at hw
          exact ⟨w, hw.symm ▸ hu, hw⟩
        have hhadj : ∀ t, G.Adj (f₀ t) (f₁ t) ∧
            horadamDecompLevel (f₀ t) = r ∧ horadamDecompLevel (f₁ t) = r + 1 := fun t ↦
          ⟨(hsingle_cross idx t t).mpr rfl,
            by rw [hsingle_lvl]; dsimp only [idx]; omega,
            by rw [hsingle_lvl]; dsimp only [idx]; omega⟩
        have hS1_img : S₁ = f₁ '' T :=
          partner_image_eq (by omega) f₀ f₁ hhadj (fun _ (h : _ ∈ S₁) ↦ h.2)
            hmate0 hmate1 hS0_img
        have hT : H₁.IsInducedHypercube m T :=
          (isInducedHypercube_image_iff f₀).mp (hS0_img ▸ hS0_cube)
        refine ⟨Sum.inr (Sum.inl (idx, ⟨T, hT⟩)), Subtype.ext ?_⟩
        dsimp only [fromDecomp]
        rw [hS_eq, hS0_img, hS1_img]
      · have har1 : a ≤ r + 1 := by omega
        let l : Fin b := ⟨r + 1 - a, by omega⟩
        let f₀ := pairBridge l
        let f₁ := pairEmb l
        let T : Set (HoradamVertex a b n) := f₁ ⁻¹' S₁
        have hS1_img : S₁ = f₁ '' T := by
          ext v
          simp only [T, Set.mem_image, Set.mem_preimage]
          refine ⟨fun hv ↦ ?_, by rintro ⟨w, hw, rfl⟩; exact hw⟩
          obtain ⟨w, hw⟩ := mem_range_horadamHeadPairEmb_of_le_level har1 hr hv.2
          have hl0 : l = ⟨r + 1 - a, by omega⟩ := rfl
          rw [← hl0] at hw
          exact ⟨w, hw.symm ▸ hv, hw⟩
        have hhadj : ∀ t, G.Adj (f₀ t) (f₁ t) ∧
            horadamDecompLevel (f₀ t) = r ∧ horadamDecompLevel (f₁ t) = r + 1 := fun t ↦
          ⟨(hpair_cross l t t).mpr rfl,
            by rw [hbridge_lvl]; dsimp only [l]; omega,
            by rw [hpair_lvl]; dsimp only [l]; omega⟩
        have hS0_img : S₀ = f₀ '' T :=
          partner_image_eq (by omega) f₁ f₀
            (fun t ↦ ⟨(hhadj t).1.symm, (hhadj t).2.2, (hhadj t).2.1⟩)
            (fun _ (h : _ ∈ S₀) ↦ h.2)
            (fun v hv ↦ let ⟨u, hu, huv⟩ := hmate1 v hv; ⟨u, hu, huv.symm⟩)
            (fun u hu ↦ let ⟨v, hv, huv⟩ := hmate0 u hu; ⟨v, hv, huv.symm⟩) hS1_img
        have hT : H₀.IsInducedHypercube m T :=
          (isInducedHypercube_image_iff f₁).mp (hS1_img ▸ hS1_cube)
        refine ⟨Sum.inr (Sum.inr (l, ⟨T, hT⟩)), Subtype.ext ?_⟩
        dsimp only [fromDecomp]
        rw [hS_eq, hS0_img, hS1_img]
  have hcard := Nat.card_congr (Equiv.ofBijective fromDecomp ⟨hinj, hsurj⟩)
  dsimp only [Dom] at hcard
  simp only [Nat.card_sum, Nat.card_prod, Nat.card_fin] at hcard
  exact hcard.symm

/-- **Theorem 11 (`\label{tm: Horadam_cube_coef}`, natural-number form)**: for `1 ≤ a`,
$c_k(\Pi^{a,b}_{n+2}) = a c_k(\Pi^{a,b}_{n+1}) + b c_k(\Pi^{a,b}_n) +
(a - 1) c_{k-1}(\Pi^{a,b}_{n+1}) + b c_{k-1}(\Pi^{a,b}_n)$ (omitting the $c_{k-1}$ terms when
$k = 0$). -/
theorem horadamCubeCoeff_add_two {a : ℕ} (ha : 1 ≤ a) (b n k : ℕ) :
    (horadamCube a b (n + 2)).inducedCubeCount k =
      a * (horadamCube a b (n + 1)).inducedCubeCount k +
        b * (horadamCube a b n).inducedCubeCount k +
        (if k = 0 then 0
         else (a - 1) * (horadamCube a b (n + 1)).inducedCubeCount (k - 1) +
           b * (horadamCube a b n).inducedCubeCount (k - 1)) := by
  cases k with
  | zero =>
    simp only [↓reduceIte, add_zero, horadamCubeCoeff_zero]
    exact horadamCount_add_two a b n
  | succ m =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    exact horadamCubeCoeff_succ_add_two ha b n m

/-- **Theorem 11**: for `1 ≤ a` and any integer `k : ℤ`,
`horadamCubeCoeffInt a b (n + 2) k` satisfies
$c_k(\Pi^{a,b}_{n+2}) = a c_k(\Pi^{a,b}_{n+1}) + b c_k(\Pi^{a,b}_n) +
(a - 1) c_{k-1}(\Pi^{a,b}_{n+1}) + b c_{k-1}(\Pi^{a,b}_n)$. -/
theorem horadamCubeCoeffInt_add_two {a : ℕ} (ha : 1 ≤ a) (b n : ℕ) (k : ℤ) :
    horadamCubeCoeffInt a b (n + 2) k =
      a * horadamCubeCoeffInt a b (n + 1) k + b * horadamCubeCoeffInt a b n k +
        (a - 1) * horadamCubeCoeffInt a b (n + 1) (k - 1) +
        b * horadamCubeCoeffInt a b n (k - 1) := by
  by_cases hk : k < 0
  · simp [horadamCubeCoeffInt_neg _ _ _ hk, horadamCubeCoeffInt_neg _ _ _ (by omega : k - 1 < 0)]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m := ⟨k.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    cases m with
    | zero =>
      have hneg : ((0 : ℕ) : ℤ) - 1 < 0 := by omega
      rw [horadamCubeCoeffInt_ofNat, horadamCubeCoeffInt_ofNat, horadamCubeCoeffInt_ofNat,
        horadamCubeCoeffInt_neg _ _ _ hneg, horadamCubeCoeffInt_neg _ _ _ hneg]
      simp only [horadamCubeCoeff_zero, mul_zero, add_zero]
      exact horadamCount_add_two a b n
    | succ r =>
      have hk1 : ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) := by omega
      rw [hk1, horadamCubeCoeffInt_ofNat, horadamCubeCoeffInt_ofNat, horadamCubeCoeffInt_ofNat,
        horadamCubeCoeffInt_ofNat, horadamCubeCoeffInt_ofNat,
        horadamCubeCoeff_succ_add_two ha b n r]
      ring

end Papers.arxiv_2410_03193
