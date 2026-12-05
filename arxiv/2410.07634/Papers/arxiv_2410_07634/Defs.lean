module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabel McGuigan, Katherine Pan, "Bipartite
   and Euclidean Gallai-Ramsey Theory", arXiv:2410.07634 (v1), https://arxiv.org/abs/2410.07634v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.GallaiRamsey
public import PaperLib.Geometry.Euclidean.EuclideanRamsey

/-!
# Shared Definitions and Embeddings for `arXiv:2410.07634v1`

Core definitions, arithmetic parameter formulas, oriented bipartite Gallai–Ramsey predicates, and
the canonical edge-to-Euclidean coordinate embedding $\phi_{n_1, n_2, a, b}$ used across
`Papers.arxiv_2410_07634` (`arXiv:2410.07634v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2410_07634.HasOrientedRainbowBipartite`,
  `Papers.arxiv_2410_07634.HasOrientedMonoBipartite`,
  `Papers.arxiv_2410_07634.IsOrientedBipartiteGallaiRamsey`: oriented bipartite rainbow/mono
  and Gallai–Ramsey predicates bridging directly to `SimpleGraph.IsGallaiRamsey`.
- `Papers.arxiv_2410_07634.bipartiteLinearBoundConst`,
  `Papers.arxiv_2410_07634.orientedBipartiteLinearConst`,
  `Papers.arxiv_2410_07634.k2tLeftSize`, `Papers.arxiv_2410_07634.k2tRightSize`,
  `Papers.arxiv_2410_07634.prismDim`: parameter definitions and closed-form identities.
- `Papers.arxiv_2410_07634.edgeConfigMap`: the bijection $\phi_{n_1, n_2, a, b}$ from edges of
  $K_{n_1, n_2}$ to $Q_{n_1, a} \ast Q_{n_2, b} \subset \mathbb{E}^{n_1 + n_2}$ and its
  congruence bridge to products of arbitrary regular simplices.

## Source correspondence

Corresponds to notation and constructions in `introduction.tex`
(Section 1), `graphnumbers.tex` (Section 2), and
`euclidean.tex` (Section 3, definition of $Q_{s,a}$ and $\phi$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_07634

/-! ### 1. Oriented Bipartite Gallai–Ramsey Predicates -/

section OrientedBipartite

/-- An edge labeling `C` of `completeBipartiteGraph (Fin n₁) (Fin n₂)` has an **oriented rainbow**
copy of `K_{s, t}` if there exist `S : Finset (Fin n₁)` of size `s` and `T : Finset (Fin n₂)` of
size `t` such that all edges across `S ×ˢ T` have pairwise distinct colors. -/
def HasOrientedRainbowBipartite {n₁ n₂ : ℕ} {κ : Type*}
    (C : (completeBipartiteGraph (Fin n₁) (Fin n₂)).EdgeLabeling κ) (s t : ℕ) : Prop :=
  ∃ (S : Finset (Fin n₁)) (T : Finset (Fin n₂)), S.card = s ∧ T.card = t ∧
    ∀ ⦃u₁ : Fin n₁⦄ ⦃v₁ : Fin n₂⦄ ⦃u₂ : Fin n₁⦄ ⦃v₂ : Fin n₂⦄,
      u₁ ∈ S → v₁ ∈ T → u₂ ∈ S → v₂ ∈ T → (u₁, v₁) ≠ (u₂, v₂) →
        C.get (.inl u₁) (.inr v₁) (SimpleGraph.completeBipartiteGraph_adj_inl_inr u₁ v₁) ≠
          C.get (.inl u₂) (.inr v₂) (SimpleGraph.completeBipartiteGraph_adj_inl_inr u₂ v₂)

/-- Definitional unfolding of `HasOrientedRainbowBipartite`. -/
lemma hasOrientedRainbowBipartite_def {n₁ n₂ : ℕ} {κ : Type*}
    (C : (completeBipartiteGraph (Fin n₁) (Fin n₂)).EdgeLabeling κ) (s t : ℕ) :
    HasOrientedRainbowBipartite C s t =
      (∃ (S : Finset (Fin n₁)) (T : Finset (Fin n₂)), S.card = s ∧ T.card = t ∧
        ∀ ⦃u₁ : Fin n₁⦄ ⦃v₁ : Fin n₂⦄ ⦃u₂ : Fin n₁⦄ ⦃v₂ : Fin n₂⦄,
          u₁ ∈ S → v₁ ∈ T → u₂ ∈ S → v₂ ∈ T → (u₁, v₁) ≠ (u₂, v₂) →
            C.get (.inl u₁) (.inr v₁) (SimpleGraph.completeBipartiteGraph_adj_inl_inr u₁ v₁) ≠
              C.get (.inl u₂) (.inr v₂)
                (SimpleGraph.completeBipartiteGraph_adj_inl_inr u₂ v₂)) := by rfl

@[simp, grind =]
theorem hasOrientedRainbowBipartite_iff {n₁ n₂ : ℕ} {κ : Type*}
    {C : (completeBipartiteGraph (Fin n₁) (Fin n₂)).EdgeLabeling κ} {s t : ℕ} :
    HasOrientedRainbowBipartite C s t ↔
      ∃ (S : Finset (Fin n₁)) (T : Finset (Fin n₂)), S.card = s ∧ T.card = t ∧
        ∀ ⦃u₁ : Fin n₁⦄ ⦃v₁ : Fin n₂⦄ ⦃u₂ : Fin n₁⦄ ⦃v₂ : Fin n₂⦄,
          u₁ ∈ S → v₁ ∈ T → u₂ ∈ S → v₂ ∈ T → (u₁, v₁) ≠ (u₂, v₂) →
            C.get (.inl u₁) (.inr v₁) (SimpleGraph.completeBipartiteGraph_adj_inl_inr u₁ v₁) ≠
              C.get (.inl u₂) (.inr v₂)
                (SimpleGraph.completeBipartiteGraph_adj_inl_inr u₂ v₂) := by rfl

/-- An oriented rainbow `K_{s, t}` yields an unoriented `HasRainbowCopy` of
`completeBipartiteGraph (Fin s) (Fin t)`. -/
theorem HasOrientedRainbowBipartite.hasRainbowCopy {n₁ n₂ : ℕ} {κ : Type*}
    {C : (completeBipartiteGraph (Fin n₁) (Fin n₂)).EdgeLabeling κ} {s t : ℕ}
    (h : HasOrientedRainbowBipartite C s t) :
    C.HasRainbowCopy (completeBipartiteGraph (Fin s) (Fin t)) := by
  obtain ⟨S, T, hS, hT, hrain⟩ := hasOrientedRainbowBipartite_iff.mp h
  exact SimpleGraph.EdgeLabeling.hasRainbowCopy_completeBipartiteGraph_fin_of_finset
    S T hS hT hrain

/-- An edge labeling `C` of `completeBipartiteGraph (Fin n₁) (Fin n₂)` has an **oriented
monochromatic** copy of `K_{s, t}` if there exist a color `c`, `S : Finset (Fin n₁)` of size `s`,
and `T : Finset (Fin n₂)` of size `t` such that every edge across `S ×ˢ T` has color `c`. -/
def HasOrientedMonoBipartite {n₁ n₂ : ℕ} {κ : Type*}
    (C : (completeBipartiteGraph (Fin n₁) (Fin n₂)).EdgeLabeling κ) (s t : ℕ) : Prop :=
  ∃ (c : κ) (S : Finset (Fin n₁)) (T : Finset (Fin n₂)), S.card = s ∧ T.card = t ∧
    ∀ u ∈ S, ∀ v ∈ T,
      C.get (.inl u) (.inr v) (SimpleGraph.completeBipartiteGraph_adj_inl_inr u v) = c

/-- Definitional unfolding of `HasOrientedMonoBipartite`. -/
lemma hasOrientedMonoBipartite_def {n₁ n₂ : ℕ} {κ : Type*}
    (C : (completeBipartiteGraph (Fin n₁) (Fin n₂)).EdgeLabeling κ) (s t : ℕ) :
    HasOrientedMonoBipartite C s t =
      (∃ (c : κ) (S : Finset (Fin n₁)) (T : Finset (Fin n₂)), S.card = s ∧ T.card = t ∧
        ∀ u ∈ S, ∀ v ∈ T,
          C.get (.inl u) (.inr v)
            (SimpleGraph.completeBipartiteGraph_adj_inl_inr u v) = c) := by rfl

@[simp, grind =]
theorem hasOrientedMonoBipartite_iff {n₁ n₂ : ℕ} {κ : Type*}
    {C : (completeBipartiteGraph (Fin n₁) (Fin n₂)).EdgeLabeling κ} {s t : ℕ} :
    HasOrientedMonoBipartite C s t ↔
      ∃ (c : κ) (S : Finset (Fin n₁)) (T : Finset (Fin n₂)), S.card = s ∧ T.card = t ∧
        ∀ u ∈ S, ∀ v ∈ T,
          C.get (.inl u) (.inr v)
            (SimpleGraph.completeBipartiteGraph_adj_inl_inr u v) = c := by rfl

/-- An oriented monochromatic `K_{s, t}` yields an unoriented `HasMonoCopy` of
`completeBipartiteGraph (Fin s) (Fin t)`. -/
theorem HasOrientedMonoBipartite.hasMonoCopy {n₁ n₂ : ℕ} {κ : Type*}
    {C : (completeBipartiteGraph (Fin n₁) (Fin n₂)).EdgeLabeling κ} {s t : ℕ}
    (h : HasOrientedMonoBipartite C s t) :
    C.HasMonoCopy (completeBipartiteGraph (Fin s) (Fin t)) := by
  obtain ⟨c, S, T, hS, hT, hmono⟩ := hasOrientedMonoBipartite_iff.mp h
  exact SimpleGraph.EdgeLabeling.hasMonoCopy_completeBipartiteGraph_fin_of_finset
    c S T hS hT hmono

/-- `completeBipartiteGraph (Fin n₁) (Fin n₂)` is **oriented `κ`-Gallai–Ramsey** for
`(K_{s₁, t₁}, K_{s₂, t₂})` if every `κ`-edge-labeling has either an oriented rainbow `K_{s₁, t₁}`
or an oriented monochromatic `K_{s₂, t₂}`. -/
def IsOrientedBipartiteGallaiRamsey (n₁ n₂ : ℕ) (κ : Type*) (s₁ t₁ s₂ t₂ : ℕ) : Prop :=
  ∀ C : (completeBipartiteGraph (Fin n₁) (Fin n₂)).EdgeLabeling κ,
    HasOrientedRainbowBipartite C s₁ t₁ ∨ HasOrientedMonoBipartite C s₂ t₂

/-- Definitional unfolding of `IsOrientedBipartiteGallaiRamsey`. -/
lemma isOrientedBipartiteGallaiRamsey_def (n₁ n₂ : ℕ) (κ : Type*) (s₁ t₁ s₂ t₂ : ℕ) :
    IsOrientedBipartiteGallaiRamsey n₁ n₂ κ s₁ t₁ s₂ t₂ =
      (∀ C : (completeBipartiteGraph (Fin n₁) (Fin n₂)).EdgeLabeling κ,
        HasOrientedRainbowBipartite C s₁ t₁ ∨ HasOrientedMonoBipartite C s₂ t₂) := by rfl

@[simp, grind =]
theorem isOrientedBipartiteGallaiRamsey_iff {n₁ n₂ : ℕ} {κ : Type*} {s₁ t₁ s₂ t₂ : ℕ} :
    IsOrientedBipartiteGallaiRamsey n₁ n₂ κ s₁ t₁ s₂ t₂ ↔
      ∀ C : (completeBipartiteGraph (Fin n₁) (Fin n₂)).EdgeLabeling κ,
        HasOrientedRainbowBipartite C s₁ t₁ ∨ HasOrientedMonoBipartite C s₂ t₂ := by rfl

/-- Oriented bipartite Gallai–Ramsey implies standard `SimpleGraph.IsGallaiRamsey`. -/
theorem IsOrientedBipartiteGallaiRamsey.isGallaiRamsey {n₁ n₂ : ℕ} {κ : Type*} {s₁ t₁ s₂ t₂ : ℕ}
    (h : IsOrientedBipartiteGallaiRamsey n₁ n₂ κ s₁ t₁ s₂ t₂) :
    (completeBipartiteGraph (Fin n₁) (Fin n₂)).IsGallaiRamsey κ
      (completeBipartiteGraph (Fin s₁) (Fin t₁))
      (completeBipartiteGraph (Fin s₂) (Fin t₂)) := by
  intro C
  rcases h C with hr | hm
  exacts [Or.inl hr.hasRainbowCopy, Or.inr hm.hasMonoCopy]

/-- Upward host monotonicity of `IsOrientedBipartiteGallaiRamsey`. -/
theorem IsOrientedBipartiteGallaiRamsey.mono_host {n₁ n₂ m₁ m₂ : ℕ} {κ : Type*}
    {s₁ t₁ s₂ t₂ : ℕ} (h₁ : n₁ ≤ m₁) (h₂ : n₂ ≤ m₂)
    (h : IsOrientedBipartiteGallaiRamsey n₁ n₂ κ s₁ t₁ s₂ t₂) :
    IsOrientedBipartiteGallaiRamsey m₁ m₂ κ s₁ t₁ s₂ t₂ := by
  intro C
  let embL : Fin n₁ ↪ Fin m₁ := Fin.castLEEmb h₁
  let embR : Fin n₂ ↪ Fin m₂ := Fin.castLEEmb h₂
  let gHom : completeBipartiteGraph (Fin n₁) (Fin n₂) →g
      completeBipartiteGraph (Fin m₁) (Fin m₂) :=
    { toFun := Sum.map embL embR
      map_rel' := by
        rintro (u | v) (u' | v') hadj
        · simp at hadj
        · exact SimpleGraph.completeBipartiteGraph_adj_inl_inr (embL u) (embR v')
        · exact SimpleGraph.completeBipartiteGraph_adj_inr_inl (embR v) (embL u')
        · simp at hadj }
  rcases h (C.pullback gHom) with ⟨S, T, hS, hT, hrain⟩ | ⟨c, S, T, hS, hT, hmono⟩
  · refine Or.inl ⟨S.map embL, T.map embR, by simpa using hS, by simpa using hT, ?_⟩
    intro u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ hne
    obtain ⟨u₁', hu₁', rfl⟩ := Finset.mem_map.mp hu₁
    obtain ⟨v₁', hv₁', rfl⟩ := Finset.mem_map.mp hv₁
    obtain ⟨u₂', hu₂', rfl⟩ := Finset.mem_map.mp hu₂
    obtain ⟨v₂', hv₂', rfl⟩ := Finset.mem_map.mp hv₂
    have hne' : (u₁', v₁') ≠ (u₂', v₂') := fun hEq ↦
      hne (by rw [(Prod.mk.inj hEq).1, (Prod.mk.inj hEq).2])
    exact hrain hu₁' hv₁' hu₂' hv₂' hne'
  · refine Or.inr ⟨c, S.map embL, T.map embR, by simpa using hS, by simpa using hT, ?_⟩
    intro u hu v hv
    obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
    exact hmono u' hu' v' hv'

end OrientedBipartite

/-! ### 2. Parameter Formulas -/

section Constants

/-- Linear constant $C_{s, t}$ for unoriented bipartite Gallai–Ramsey bounds on $K_{n, n}$:
`3 * (s - 1) * s^(2*t) * t^(2*t)` for `s, t ≥ 2`, and `(t - 1)^2 + 1` or `(s - 1)^2 + 1` in the
star cases `s = 1` or `t = 1`. -/
def bipartiteLinearBoundConst (s t : ℕ) : ℕ :=
  if s ≤ 1 then (t - 1) ^ 2 + 1
  else if t ≤ 1 then (s - 1) ^ 2 + 1
  else 3 * (s - 1) * s ^ (2 * t) * t ^ (2 * t)

/-- Definitional unfolding of `bipartiteLinearBoundConst`. -/
lemma bipartiteLinearBoundConst_def (s t : ℕ) :
    bipartiteLinearBoundConst s t =
      if s ≤ 1 then (t - 1) ^ 2 + 1
      else if t ≤ 1 then (s - 1) ^ 2 + 1
      else 3 * (s - 1) * s ^ (2 * t) * t ^ (2 * t) := by rfl

/-- When `2 ≤ s` and `2 ≤ t`, `bipartiteLinearBoundConst s t = 3 * (s - 1) * s^(2*t) * t^(2*t)`. -/
theorem bipartiteLinearBoundConst_eq_of_two_le {s t : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t) :
    bipartiteLinearBoundConst s t = 3 * (s - 1) * s ^ (2 * t) * t ^ (2 * t) := by
  have hs' : ¬ s ≤ 1 := by omega
  have ht' : ¬ t ≤ 1 := by omega
  simp [bipartiteLinearBoundConst_def, hs', ht']

/-- Positivity of `bipartiteLinearBoundConst s t` for all `s, t : ℕ`. -/
theorem bipartiteLinearBoundConst_pos (s t : ℕ) : 0 < bipartiteLinearBoundConst s t := by
  rw [bipartiteLinearBoundConst_def]
  split_ifs with hs ht
  · omega
  · omega
  · have hs1 : 0 < s - 1 := by omega
    have hs0 : 0 < s := by omega
    have ht0 : 0 < t := by omega
    positivity

/-- Symmetrized linear constant for oriented bipartite Gallai–Ramsey bounds on $K_{n, n}$. -/
def orientedBipartiteLinearConst (s t : ℕ) : ℕ :=
  max (bipartiteLinearBoundConst s t) (bipartiteLinearBoundConst t s)

/-- Definitional unfolding of `orientedBipartiteLinearConst`. -/
lemma orientedBipartiteLinearConst_def (s t : ℕ) :
    orientedBipartiteLinearConst s t =
      max (bipartiteLinearBoundConst s t) (bipartiteLinearBoundConst t s) := by rfl

/-- Positivity of `orientedBipartiteLinearConst s t`. -/
theorem orientedBipartiteLinearConst_pos (s t : ℕ) : 0 < orientedBipartiteLinearConst s t :=
  lt_of_lt_of_le (bipartiteLinearBoundConst_pos s t) (le_max_left _ _)

/-- Left part size $n_1(r, t) = (6(t - 1) - 1)r + 2$ for the $K_{2, t}$ Gallai–Ramsey bound. -/
def k2tLeftSize (r t : ℕ) : ℕ :=
  (6 * (t - 1) - 1) * r + 2

/-- Definitional unfolding of `k2tLeftSize`. -/
lemma k2tLeftSize_def (r t : ℕ) :
    k2tLeftSize r t = (6 * (t - 1) - 1) * r + 2 := by rfl

/-- Right part size $n_2(r, t) = 2(t - 1)\binom{6(t - 1)}{2} + 3(t - 1)(r + 1) + 1$ for the
$K_{2, t}$ Gallai–Ramsey bound. -/
def k2tRightSize (r t : ℕ) : ℕ :=
  2 * (t - 1) * (6 * (t - 1)).choose 2 + 3 * (t - 1) * (r + 1) + 1

/-- Definitional unfolding of `k2tRightSize`. -/
lemma k2tRightSize_def (r t : ℕ) :
    k2tRightSize r t =
      2 * (t - 1) * (6 * (t - 1)).choose 2 + 3 * (t - 1) * (r + 1) + 1 := by rfl

/-- Euclidean ambient dimension for right prismatic polytopes
$Q_t = \Delta_1(a) \ast \Delta_{t-1}(b)$:
`d = (6(t - 1) - 1)r + 3(t - 1)(r + 1) + 2(t - 1) * choose(6(t - 1), 2) + 3`. -/
def prismDim (t r : ℕ) : ℕ :=
  (6 * (t - 1) - 1) * r + 3 * (t - 1) * (r + 1) +
    2 * (t - 1) * (6 * (t - 1)).choose 2 + 3

/-- Definitional unfolding of `prismDim`. -/
lemma prismDim_def (t r : ℕ) :
    prismDim t r =
      (6 * (t - 1) - 1) * r + 3 * (t - 1) * (r + 1) +
        2 * (t - 1) * (6 * (t - 1)).choose 2 + 3 :=
  by rfl

/-- `prismDim t r` equals the sum `k2tLeftSize r t + k2tRightSize r t`. -/
theorem prismDim_eq_add (t r : ℕ) :
    prismDim t r = k2tLeftSize r t + k2tRightSize r t := by
  rw [prismDim_def, k2tLeftSize_def, k2tRightSize_def]
  omega

/-- Specialization at `t = 2` (rectangles): `prismDim 2 r = 8 * r + 36`. -/
@[simp]
theorem prismDim_two (r : ℕ) : prismDim 2 r = 8 * r + 36 := by
  rw [prismDim_def]
  have hchoose : (6 * (2 - 1)).choose 2 = 15 := by decide
  rw [hchoose]
  omega

end Constants

/-! ### 3. Edge-to-Euclidean Coordinate Embedding $\phi_{n_1, n_2, a, b}$ -/

section EdgeConfigEmbedding

/-- Canonical map $\phi_{n_1, n_2, a, b} : [n_1] \times [n_2] \to \mathbb{E}^{n_1 + n_2}$ sending
edge $(i, j)$ of $K_{n_1, n_2}$ to $(a/\sqrt{2}) e_i \oplus (b/\sqrt{2}) e_j \in Q_{n_1, a} \ast
Q_{n_2, b}$. -/
noncomputable def edgeConfigMap (n₁ n₂ : ℕ) (a b : ℝ) (p : Fin n₁ × Fin n₂) :
    EuclideanSpace ℝ (Fin (n₁ + n₂)) :=
  EuclideanSpace.concat
    (EuclideanSpace.single p.1 (a / Real.sqrt 2))
    (EuclideanSpace.single p.2 (b / Real.sqrt 2))

/-- Definitional unfolding of `edgeConfigMap`. -/
lemma edgeConfigMap_def (n₁ n₂ : ℕ) (a b : ℝ) (p : Fin n₁ × Fin n₂) :
    edgeConfigMap n₁ n₂ a b p =
      EuclideanSpace.concat
        (EuclideanSpace.single p.1 (a / Real.sqrt 2))
        (EuclideanSpace.single p.2 (b / Real.sqrt 2)) := by rfl

@[simp]
theorem edgeConfigMap_apply (n₁ n₂ : ℕ) (a b : ℝ) (i : Fin n₁) (j : Fin n₂) :
    edgeConfigMap n₁ n₂ a b (i, j) =
      EuclideanSpace.concat
        (EuclideanSpace.single i (a / Real.sqrt 2))
        (EuclideanSpace.single j (b / Real.sqrt 2)) := by rfl

/-- When `a ≠ 0` and `b ≠ 0`, `edgeConfigMap n₁ n₂ a b` is injective on `Fin n₁ × Fin n₂`. -/
theorem edgeConfigMap_injective {n₁ n₂ : ℕ} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Function.Injective (edgeConfigMap n₁ n₂ a b) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  simp only [edgeConfigMap_apply, EuclideanSpace.concat_inj] at h
  exact Prod.ext
    (EuclideanSpace.injective_single_div_sqrt_two ha h.1)
    (EuclideanSpace.injective_single_div_sqrt_two hb h.2)

/-- Every value of `edgeConfigMap n₁ n₂ a b` lies in
`regularSimplexCoord n₁ a * regularSimplexCoord n₂ b`. -/
theorem edgeConfigMap_mem_euclideanProd (n₁ n₂ : ℕ) (a b : ℝ) (p : Fin n₁ × Fin n₂) :
    edgeConfigMap n₁ n₂ a b p ∈
      (EuclideanSpace.regularSimplexCoord n₁ a).euclideanProd
        (EuclideanSpace.regularSimplexCoord n₂ b) :=
  Set.mem_euclideanProd.mpr
    ⟨_, ⟨p.1, rfl⟩, _, ⟨p.2, rfl⟩, rfl⟩

/-- The range of `edgeConfigMap n₁ n₂ a b` equals
`(regularSimplexCoord n₁ a).euclideanProd (regularSimplexCoord n₂ b)`. -/
theorem range_edgeConfigMap (n₁ n₂ : ℕ) (a b : ℝ) :
    Set.range (edgeConfigMap n₁ n₂ a b) =
      (EuclideanSpace.regularSimplexCoord n₁ a).euclideanProd
        (EuclideanSpace.regularSimplexCoord n₂ b) := by
  ext z
  simp only [Set.mem_range, Prod.exists, edgeConfigMap_apply, Set.mem_euclideanProd,
    EuclideanSpace.mem_regularSimplexCoord]
  constructor
  · rintro ⟨i, j, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
  · rintro ⟨x, ⟨i, rfl⟩, y, ⟨j, rfl⟩, rfl⟩
    exact ⟨i, j, rfl⟩

/-- The image of a rectangular edge block `S ×ˢ T` under `edgeConfigMap n₁ n₂ a b` equals the
Euclidean product of the coordinate simplex slices for `S` and `T`. -/
theorem image_edgeConfigMap_product {n₁ n₂ : ℕ} (a b : ℝ)
    (S : Finset (Fin n₁)) (T : Finset (Fin n₂)) :
    edgeConfigMap n₁ n₂ a b '' ((S ×ˢ T : Finset (Fin n₁ × Fin n₂)) :
        Set (Fin n₁ × Fin n₂)) =
      Set.euclideanProd
        ((fun i : Fin n₁ ↦ EuclideanSpace.single i (a / Real.sqrt 2)) '' (S : Set (Fin n₁)))
        ((fun j : Fin n₂ ↦ EuclideanSpace.single j (b / Real.sqrt 2)) '' (T : Set (Fin n₂))) := by
  ext z
  simp only [Set.mem_image, Finset.mem_coe, Finset.mem_product, Prod.exists,
    edgeConfigMap_apply, Set.mem_euclideanProd]
  constructor
  · rintro ⟨i, j, ⟨hi, hj⟩, rfl⟩
    exact ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
  · rintro ⟨x, ⟨i, hi, rfl⟩, y, ⟨j, hj, rfl⟩, rfl⟩
    exact ⟨i, j, ⟨hi, hj⟩, rfl⟩

/-- Congruence bridge: for `1 ≤ s`, `1 ≤ t`, `0 < a`, `0 < b`, any `K₁` and `K₂` satisfying
`IsRegularSimplexConfig (s - 1) a` and `IsRegularSimplexConfig (t - 1) b`, and any subsets
`S : Finset (Fin n₁)` of size `s` and `T : Finset (Fin n₂)` of size `t`, the product
`K₁.euclideanProd K₂` is congruent to `edgeConfigMap n₁ n₂ a b '' (S ×ˢ T)`. -/
theorem areCongruent_euclideanProd_image_edgeConfigMap {n₁ n₂ d₁ d₂ s t : ℕ}
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 1 ≤ s) (ht : 1 ≤ t)
    {K₁ : Set (EuclideanSpace ℝ (Fin d₁))} {K₂ : Set (EuclideanSpace ℝ (Fin d₂))}
    (hK₁ : K₁.IsRegularSimplexConfig (s - 1) a)
    (hK₂ : K₂.IsRegularSimplexConfig (t - 1) b)
    {S : Finset (Fin n₁)} {T : Finset (Fin n₂)} (hS : S.card = s) (hT : T.card = t) :
    (K₁.euclideanProd K₂).AreCongruent
      (edgeConfigMap n₁ n₂ a b '' ((S ×ˢ T : Finset (Fin n₁ × Fin n₂)) :
        Set (Fin n₁ × Fin n₂))) := by
  have hS_reg := EuclideanSpace.isRegularSimplexConfig_image_single_div_sqrt_two
    (s := n₁) (k := s - 1) ha (by omega : S.card = (s - 1) + 1)
  have hT_reg := EuclideanSpace.isRegularSimplexConfig_image_single_div_sqrt_two
    (s := n₂) (k := t - 1) hb (by omega : T.card = (t - 1) + 1)
  rw [image_edgeConfigMap_product]
  exact (hK₁.areCongruent hS_reg).euclideanProd (hK₂.areCongruent hT_reg)

end EdgeConfigEmbedding

end Papers.arxiv_2410_07634
