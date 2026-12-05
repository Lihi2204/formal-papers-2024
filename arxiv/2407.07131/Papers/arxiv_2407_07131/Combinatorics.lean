module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheyan Wan, "A matrix solution to any
   polygon equation", arXiv:2407.07131, https://arxiv.org/abs/2407.07131, DOI:
   https://doi.org/10.4310/ATMP.251120034604. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.CombinatorialSphere
public import Mathlib.Order.Hom.PowersetCard

/-!
# Combinatorics of Polygon Triangulations and Pachner Moves

Combinatorial infrastructure for triangulations of the $n$-gon and elementary Pachner moves on
$0$-indexed vertices `Fin n`: $(n - 3)$-simplices and omitted vertex pairs, lexicographical
enumeration, initial and final triangulations, bundled Pachner moves and bistellar flips, and the
explicit move sequences `lhsMoves` and `rhsMoves` realizing the $n$-gon confluence ($n \ge 5$).

## Main declarations

- `Papers.arxiv_2407_07131.Simplex`, `Papers.arxiv_2407_07131.OmittedPair`,
  `Papers.arxiv_2407_07131.simplexOfOmittedPair`, `Papers.arxiv_2407_07131.mkOmittedPair`,
  `Papers.arxiv_2407_07131.simplexOmitting`, `Papers.arxiv_2407_07131.triangulationComplex`,
  `Papers.arxiv_2407_07131.isPure_triangulationComplex`
- `Papers.arxiv_2407_07131.simplexLexKey`,
  `Papers.arxiv_2407_07131.simplexLexKey_simplexOmitting_lt_iff`,
  `Papers.arxiv_2407_07131.triangulationEnum`,
  `Papers.arxiv_2407_07131.triangulationEnum_eq_of_strictMono`
- `Papers.arxiv_2407_07131.initialPairEmbed`, `Papers.arxiv_2407_07131.initialTriangulation`,
  `Papers.arxiv_2407_07131.finalTriangulation`, `Papers.arxiv_2407_07131.card_initialTriangulation`,
  `Papers.arxiv_2407_07131.card_finalTriangulation`
- `Papers.arxiv_2407_07131.PachnerMove`, `Papers.arxiv_2407_07131.PachnerMove.inSimplex`,
  `Papers.arxiv_2407_07131.PachnerMove.outSimplex`,
  `Papers.arxiv_2407_07131.PachnerMove.IsApplicable`, `Papers.arxiv_2407_07131.PachnerMove.apply`,
  `Papers.arxiv_2407_07131.PachnerMove.isCombinatorialSphere_triangulationComplex_apply_iff`,
  `Papers.arxiv_2407_07131.applyMoves`, `Papers.arxiv_2407_07131.AreApplicable`,
  `Papers.arxiv_2407_07131.card_applyMoves`
- `Papers.arxiv_2407_07131.lhsMoves`, `Papers.arxiv_2407_07131.rhsMoves`,
  `areApplicable_lhsMoves`, `areApplicable_rhsMoves`,
  `Papers.arxiv_2407_07131.applyMoves_lhsMoves`, `Papers.arxiv_2407_07131.applyMoves_rhsMoves`,
  `Papers.arxiv_2407_07131.applyMoves_lhsMoves_eq_rhsMoves`

## Source correspondence

- `\label{sec:polygon}`, `\label{eq:pairs}`, `\label{eq:n-gon-odd}`, `\label{eq:n-gon-even}`
  (`polygon.tex`, lines 367–434).
- `\label{sec:matrices}` (`polygon.tex`, lines 458–483).
-/

@[expose] public section

namespace Papers.arxiv_2407_07131

/-! ### 1. Canonical simplex and omitted-pair carriers -/

/-- An $(n - 3)$-simplex on `Fin n`, represented as an $(n - 2)$-element subset. -/
abbrev Simplex (n : ℕ) : Type := Set.powersetCard (Fin n) (n - 2)
/-- An unordered pair of omitted vertices in `Fin n`, represented as a $2$-element subset. -/
abbrev OmittedPair (n : ℕ) : Type := Set.powersetCard (Fin n) 2

/-- Complement equivalence between omitted vertex pairs and $(n - 3)$-simplices when $2 \le n$. -/
def simplexOfOmittedPair {n : ℕ} (hn : 2 ≤ n) : OmittedPair n ≃ Simplex n :=
  Set.powersetCard.compl (by rw [Fintype.card_fin]; omega)
theorem simplexOfOmittedPair_def {n : ℕ} (hn : 2 ≤ n) :
    simplexOfOmittedPair hn = Set.powersetCard.compl (by rw [Fintype.card_fin]; omega) := rfl
@[simp, grind =] theorem coe_simplexOfOmittedPair {n : ℕ} (hn : 2 ≤ n) (p : OmittedPair n) :
    ((simplexOfOmittedPair hn p : Simplex n) : Finset (Fin n)) = (p : Finset (Fin n))ᶜ := rfl
@[simp, grind =] theorem mem_simplexOfOmittedPair {n : ℕ} (hn : 2 ≤ n) (p : OmittedPair n)
    (x : Fin n) : x ∈ simplexOfOmittedPair hn p ↔ x ∉ p := Finset.mem_compl
@[simp, grind =] theorem mem_simplexOfOmittedPair_symm {n : ℕ} (hn : 2 ≤ n) (s : Simplex n)
    (x : Fin n) : x ∈ (simplexOfOmittedPair hn).symm s ↔ x ∉ s := Finset.mem_compl

/-- The $2$-element subset `{i, j}` of `Fin n` determined by two distinct vertices `i ≠ j`. -/
def mkOmittedPair {n : ℕ} (i j : Fin n) (hij : i ≠ j) : OmittedPair n :=
  Set.powersetCard.ofCard (s := {i, j}) (Finset.card_pair hij)
theorem mkOmittedPair_def {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    mkOmittedPair i j hij = Set.powersetCard.ofCard (s := {i, j}) (Finset.card_pair hij) := rfl
@[simp, grind =] theorem coe_mkOmittedPair {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    (mkOmittedPair i j hij : Finset (Fin n)) = {i, j} := rfl
@[simp, grind =] theorem mem_mkOmittedPair_iff {n : ℕ} {i j x : Fin n} (hij : i ≠ j) :
    x ∈ mkOmittedPair i j hij ↔ x = i ∨ x = j := by
  change x ∈ ({i, j} : Finset (Fin n)) ↔ x = i ∨ x = j; simp
theorem mkOmittedPair_comm {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    mkOmittedPair i j hij = mkOmittedPair j i hij.symm := Subtype.ext (Finset.pair_comm i j)
@[simp, grind =] theorem mkOmittedPair_eq_iff {n : ℕ} {i₁ j₁ i₂ j₂ : Fin n} (h₁ : i₁ ≠ j₁)
    (h₂ : i₂ ≠ j₂) : mkOmittedPair i₁ j₁ h₁ = mkOmittedPair i₂ j₂ h₂ ↔
      ({i₁, j₁} : Finset (Fin n)) = {i₂, j₂} := Subtype.ext_iff

/-- The $(n - 3)$-simplex on `Fin n` obtained by omitting two distinct vertices `i` and `j`. -/
def simplexOmitting {n : ℕ} (hn : 2 ≤ n) (i j : Fin n) (hij : i ≠ j) : Simplex n :=
  simplexOfOmittedPair hn (mkOmittedPair i j hij)
theorem simplexOmitting_def {n : ℕ} (hn : 2 ≤ n) (i j : Fin n) (hij : i ≠ j) :
    simplexOmitting hn i j hij = simplexOfOmittedPair hn (mkOmittedPair i j hij) := rfl
@[simp, grind =] theorem coe_simplexOmitting {n : ℕ} (hn : 2 ≤ n) (i j : Fin n) (hij : i ≠ j) :
    (simplexOmitting hn i j hij : Finset (Fin n)) = ({i, j} : Finset (Fin n))ᶜ := rfl
@[simp, grind =] theorem mem_simplexOmitting_iff {n : ℕ} (hn : 2 ≤ n) {i j x : Fin n}
    (hij : i ≠ j) : x ∈ simplexOmitting hn i j hij ↔ x ≠ i ∧ x ≠ j := by
  rw [simplexOmitting_def, mem_simplexOfOmittedPair, mem_mkOmittedPair_iff, not_or]
theorem simplexOmitting_comm {n : ℕ} (hn : 2 ≤ n) (i j : Fin n) (hij : i ≠ j) :
    simplexOmitting hn i j hij = simplexOmitting hn j i hij.symm := by
  rw [simplexOmitting_def, simplexOmitting_def, mkOmittedPair_comm]
@[simp, grind =] theorem simplexOmitting_eq_iff {n : ℕ} (hn : 2 ≤ n) {i₁ j₁ i₂ j₂ : Fin n}
    (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂) : simplexOmitting hn i₁ j₁ h₁ = simplexOmitting hn i₂ j₂ h₂ ↔
      ({i₁, j₁} : Finset (Fin n)) = {i₂, j₂} := by
  rw [simplexOmitting_def, simplexOmitting_def, Equiv.apply_eq_iff_eq, mkOmittedPair_eq_iff]

private lemma finset_pair_eq_iff {α : Type*} [DecidableEq α] {a b c d : α} :
    ({a, b} : Finset α) = {c, d} ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  simp only [Finset.ext_iff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun h ↦ ?_, fun h x ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto⟩
  have h1 := (h a).mp (.inl rfl); have h2 := (h b).mp (.inr rfl)
  have h3 := (h c).mpr (.inl rfl); have h4 := (h d).mpr (.inr rfl)
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp_all

@[grind =] theorem simplexOmitting_inj_right {n : ℕ} (hn : 2 ≤ n) {q x y : Fin n}
    (hx : q ≠ x) (hy : q ≠ y) :
    simplexOmitting hn q x hx = simplexOmitting hn q y hy ↔ x = y := by
  rw [simplexOmitting_eq_iff, finset_pair_eq_iff]
  exact ⟨fun h ↦ h.elim (·.2) (fun h' ↦ absurd h'.1 hy), fun h ↦ .inl ⟨rfl, h⟩⟩

/-- Ordered-pair injectivity for `simplexOmitting` when `i₁ < j₁` and `i₂ < j₂`. -/
theorem simplexOmitting_eq_iff_of_lt {n : ℕ} (hn : 2 ≤ n) {i₁ j₁ i₂ j₂ : Fin n}
    (h₁ : i₁ < j₁) (h₂ : i₂ < j₂) :
    simplexOmitting hn i₁ j₁ h₁.ne = simplexOmitting hn i₂ j₂ h₂.ne ↔ i₁ = i₂ ∧ j₁ = j₂ := by
  rw [simplexOmitting_eq_iff, finset_pair_eq_iff]
  exact ⟨fun h ↦ h.elim id (fun ⟨e₁, e₂⟩ ↦ absurd (e₁ ▸ e₂ ▸ h₁) (asymm h₂)), .inl⟩

/-- Every $(n - 3)$-simplex on `Fin n` ($2 \le n$) omits a strictly ordered vertex pair `i < j`. -/
theorem exists_lt_simplexOmitting {n : ℕ} (hn : 2 ≤ n) (s : Simplex n) :
    ∃ i j : Fin n, ∃ hij : i < j, s = simplexOmitting hn i j hij.ne := by
  obtain ⟨i, j, hij, hp⟩ := Finset.card_eq_two.mp ((simplexOfOmittedPair hn).symm s).prop
  have hs : s = simplexOmitting hn i j hij := (simplexOfOmittedPair hn).symm.injective
    (by rw [simplexOmitting_def, Equiv.symm_apply_apply]; exact Subtype.ext hp)
  exact (lt_or_gt_of_ne hij).elim (fun h ↦ ⟨i, j, h, hs⟩)
    (fun h ↦ ⟨j, i, h, hs.trans (simplexOmitting_comm hn i j hij)⟩)

/-- The simplicial precomplex on `Fin n` generated by a finite family `T` of $(n - 3)$-simplices. -/
def triangulationComplex {n : ℕ} (T : Finset (Simplex n)) : PreAbstractSimplicialComplex (Fin n) :=
  PreAbstractSimplicialComplex.ofFacetFinset (T.image Subtype.val)
theorem triangulationComplex_def {n : ℕ} (T : Finset (Simplex n)) : triangulationComplex T =
    PreAbstractSimplicialComplex.ofFacetFinset (T.image Subtype.val) := rfl
@[simp, grind =] theorem mem_triangulationComplex_iff {n : ℕ} {T : Finset (Simplex n)}
    {ρ : Finset (Fin n)} : ρ ∈ triangulationComplex T ↔ ρ.Nonempty ∧ ∃ s ∈ T, ρ ⊆ s.val := by
  rw [triangulationComplex_def, PreAbstractSimplicialComplex.mem_ofFacetFinset_iff]; simp

/-- For $3 \le n$, `triangulationComplex T` is pure of dimension $n - 3$. -/
theorem isPure_triangulationComplex {n : ℕ} (hn : 3 ≤ n) (T : Finset (Simplex n)) :
    (triangulationComplex T).IsPure (n - 3) :=
  PreAbstractSimplicialComplex.isPure_ofFacetFinset fun _ hφ ↦ by
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hφ; have hc : s.val.card = n - 2 := s.prop; omega

/-! ### 2. Lexicographical ordering of simplices and canonical triangulation enumeration -/

/-- Sorted vertex tuple of an $(n - 3)$-simplex in `Lex (Fin (n - 2) → Fin n)`. -/
noncomputable def simplexLexKey {n : ℕ} (s : Simplex n) : Lex (Fin (n - 2) → Fin n) :=
  toLex ⇑(Set.powersetCard.ofFinEmbEquiv.symm s)
theorem simplexLexKey_def {n : ℕ} (s : Simplex n) :
    simplexLexKey s = toLex ⇑(Set.powersetCard.ofFinEmbEquiv.symm s) := rfl
theorem simplexLexKey_injective {n : ℕ} : Function.Injective (@simplexLexKey n) :=
  fun _ _ h ↦ Set.powersetCard.ofFinEmbEquiv.symm.injective
    (DFunLike.ext _ _ (congr_fun (toLex.injective h)))
@[simp, grind =] theorem simplexLexKey_inj {n : ℕ} {s₁ s₂ : Simplex n} :
    simplexLexKey s₁ = simplexLexKey s₂ ↔ s₁ = s₂ := simplexLexKey_injective.eq_iff

private lemma simplexLexKey_simplexOmitting_lt_of_gt {n : ℕ} (hn : 2 ≤ n) (q : Fin n)
    {x y : Fin n} (hx : x ≠ q) (hy : y ≠ q) (hyx : y < x) :
    simplexLexKey (simplexOmitting hn q x hx.symm) <
      simplexLexKey (simplexOmitting hn q y hy.symm) := by
  let sx := simplexOmitting hn q x hx.symm; let sy := simplexOmitting hn q y hy.symm
  let fx := Set.powersetCard.ofFinEmbEquiv.symm sx; let fy := Set.powersetCard.ofFinEmbEquiv.symm sy
  have hysx : y ∈ sx := (mem_simplexOmitting_iff hn hx.symm).mpr ⟨hy, hyx.ne⟩
  have hysy : y ∉ sy := fun h ↦ ((mem_simplexOmitting_iff hn hy.symm).mp h).2 rfl
  obtain ⟨k, hfk⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem sx y).mpr hysx
  have hlow : ∀ z : Fin n, z < y → (z ∈ sx ↔ z ∈ sy) := fun z hz ↦ by
    simp only [sx, sy, mem_simplexOmitting_iff]
    exact ⟨fun h ↦ ⟨h.1, hz.ne⟩, fun h ↦ ⟨h.1, (hz.trans hyx).ne⟩⟩
  have hprefix : ∀ d : ℕ, ∀ j : Fin (n - 2), j.val = d → j < k → fx j = fy j := by
    intro d; induction d using Nat.strongRecOn with
    | ind d ih =>
      intro j rfl hj; have hjy : fx j < y := hfk ▸ fx.strictMono hj
      obtain ⟨i, hi⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem sy _).mpr
        ((hlow (fx j) hjy).mp
          ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem sx _).mp ⟨j, rfl⟩))
      have hji : j ≤ i := by
        by_contra! h; exact h.ne (fx.injective ((ih i.val h i rfl (h.trans hj)).trans hi))
      have hle₁ : fy j ≤ fx j := hi ▸ fy.monotone hji
      obtain ⟨i', hi'⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem sx _).mpr
        ((hlow (fy j) (lt_of_le_of_lt hle₁ hjy)).mpr
          ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem sy _).mp ⟨j, rfl⟩))
      have hji' : j ≤ i' := by
        by_contra! h; exact h.ne (fy.injective ((ih i'.val h i' rfl (h.trans hj)).symm.trans hi'))
      exact le_antisymm (hi' ▸ fx.monotone hji') hle₁
  have hlt_k : fx k < fy k := by
    rw [hfk]; by_contra! hle; rcases hle.eq_or_lt with heq | hlt
    · exact hysy (heq ▸ (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem sy _).mp ⟨k, rfl⟩)
    · obtain ⟨i', hi'⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem sx _).mpr
        ((hlow (fy k) hlt).mpr
          ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem sy _).mp ⟨k, rfl⟩))
      rcases lt_or_ge i' k with hik | hki
      · exact hik.ne (fy.injective ((hprefix i'.val i' rfl hik).symm.trans hi'))
      · exact absurd (lt_of_le_of_lt (hfk ▸ fx.monotone hki) (hi' ▸ hlt)) (lt_irrefl _)
  exact ⟨k, fun j hj ↦ hprefix j.val j rfl hj, hlt_k⟩

/-- Order-reversal characterization for $(n - 3)$-simplices sharing one omitted vertex `q`:
omitting a larger second vertex `x > y` yields a lexicographically smaller sorted vertex tuple. -/
theorem simplexLexKey_simplexOmitting_lt_iff {n : ℕ} (hn : 2 ≤ n) (q x y : Fin n)
    (hx : x ≠ q) (hy : y ≠ q) :
    simplexLexKey (simplexOmitting hn q x hx.symm) <
      simplexLexKey (simplexOmitting hn q y hy.symm) ↔ y < x := by
  refine ⟨fun hlt ↦ ?_, simplexLexKey_simplexOmitting_lt_of_gt hn q hx hy⟩
  rcases lt_trichotomy y x with hyx | rfl | hxy
  · exact hyx
  · exact absurd hlt (lt_irrefl _)
  · exact absurd hlt (asymm (simplexLexKey_simplexOmitting_lt_of_gt hn q hy hx hxy))

/-- Canonical enumeration `Fin T.card ≃ T` of `T` in strictly increasing lexicographical order of
`simplexLexKey`. -/
noncomputable def triangulationEnum {n : ℕ} (T : Finset (Simplex n)) : Fin T.card ≃ T :=
  let emb : Simplex n ↪ Lex (Fin (n - 2) → Fin n) := ⟨simplexLexKey, simplexLexKey_injective⟩
  ((T.map emb).orderIsoOfFin (Finset.card_map emb)).toEquiv.trans
    { toFun := fun y ↦ ⟨(Finset.mem_map.mp y.2).choose, (Finset.mem_map.mp y.2).choose_spec.1⟩
      invFun := fun s ↦ ⟨emb s.1, Finset.mem_map_of_mem emb s.2⟩
      left_inv := fun y ↦ Subtype.ext (Finset.mem_map.mp y.2).choose_spec.2
      right_inv := fun s ↦ Subtype.ext <|
        emb.injective (Finset.mem_map.mp (Finset.mem_map_of_mem emb s.2)).choose_spec.2 }

theorem simplexLexKey_triangulationEnum {n : ℕ} (T : Finset (Simplex n)) (k : Fin T.card) :
    simplexLexKey (triangulationEnum T k).1 =
      ((T.map ⟨simplexLexKey, simplexLexKey_injective⟩).orderIsoOfFin (Finset.card_map _) k).1 := by
  let emb : Simplex n ↪ Lex (Fin (n - 2) → Fin n) := ⟨simplexLexKey, simplexLexKey_injective⟩
  exact (Finset.mem_map.mp (((T.map emb).orderIsoOfFin (Finset.card_map emb) k).2)).choose_spec.2
theorem strictMono_simplexLexKey_triangulationEnum {n : ℕ} (T : Finset (Simplex n)) :
    StrictMono (fun k : Fin T.card ↦ simplexLexKey (triangulationEnum T k).1) := by
  intro i j hij; dsimp only; rw [simplexLexKey_triangulationEnum, simplexLexKey_triangulationEnum]
  exact ((T.map ⟨simplexLexKey, simplexLexKey_injective⟩).orderIsoOfFin
    (Finset.card_map _)).strictMono hij
@[simp, grind =] theorem simplexLexKey_triangulationEnum_lt_iff {n : ℕ} {T : Finset (Simplex n)}
    {i j : Fin T.card} :
    simplexLexKey (triangulationEnum T i).1 < simplexLexKey (triangulationEnum T j).1 ↔ i < j :=
  (strictMono_simplexLexKey_triangulationEnum T).lt_iff_lt

/-- Uniqueness of `triangulationEnum` up to `finCongr`. -/
theorem triangulationEnum_eq_of_strictMono {n m : ℕ} {T : Finset (Simplex n)} (e : Fin m ≃ T)
    (he : StrictMono (fun k : Fin m ↦ simplexLexKey (e k).1)) (hm : m = T.card) (k : Fin m) :
    e k = triangulationEnum T (finCongr hm k) := by
  subst hm
  have hrange : Set.range (fun i ↦ simplexLexKey (e i).1) =
      Set.range (fun i ↦ simplexLexKey (triangulationEnum T i).1) := by
    ext y; exact ⟨fun ⟨i, hi⟩ ↦ ⟨(triangulationEnum T).symm (e i), by simp [hi]⟩,
      fun ⟨i, hi⟩ ↦ ⟨e.symm (triangulationEnum T i), by simp [hi]⟩⟩
  exact Subtype.ext <| simplexLexKey_injective <| congr_fun
    ((StrictMono.range_inj_of_wellFoundedLT he
      (strictMono_simplexLexKey_triangulationEnum T)).mp hrange) k

/-! ### 3. Initial and final triangulations of the $n$-gon -/

private lemma card_lowerTriangular (m : ℕ) :
    Fintype.card {p : Fin m × Fin m // p.2 ≤ p.1} = m * (m + 1) / 2 := by
  let e : {p : Fin m × Fin m // p.2 ≤ p.1} ⊕ {p : Fin m × Fin m // p.2 ≤ p.1} ≃
      Fin m × Fin (m + 1) :=
    { toFun := Sum.elim (fun ⟨⟨r, c⟩, _⟩ ↦ (r, ⟨c.val, by have := c.isLt; omega⟩))
        (fun ⟨⟨r, c⟩, _⟩ ↦
          (⟨m - 1 - r.val, by have := r.isLt; omega⟩, ⟨m - c.val, by have := c.isLt; omega⟩))
      invFun := fun ⟨x, y⟩ ↦
        if h : y.val ≤ x.val then Sum.inl ⟨(x, ⟨y.val, by have := x.isLt; omega⟩), h⟩
        else Sum.inr ⟨(⟨m - 1 - x.val, by have := x.isLt; omega⟩,
          ⟨m - y.val, by have := x.isLt; have := y.isLt; omega⟩),
          by rw [Fin.le_def]; dsimp; have := x.isLt; have := y.isLt; omega⟩
      left_inv := by
        rintro (⟨⟨r, c⟩, hcr⟩ | ⟨⟨r, c⟩, hcr⟩)
        · have hcr' : c.val ≤ r.val := hcr; simp only [Sum.elim_inl, hcr', ↓reduceDIte]
        · have hnot : ¬ m - c.val ≤ m - 1 - r.val := by
            have := r.isLt; have := c.isLt; have : c.val ≤ r.val := hcr; omega
          simp only [Sum.elim_inr, hnot, ↓reduceDIte]
          congr 1; ext <;> dsimp <;> have := r.isLt <;> have := c.isLt <;> omega
      right_inv := fun ⟨x, y⟩ ↦ by
        by_cases h : y.val ≤ x.val
        · simp only [h, ↓reduceDIte, Sum.elim_inl]
        · simp only [h, ↓reduceDIte, Sum.elim_inr]
          ext <;> dsimp <;> have := x.isLt <;> have := y.isLt <;> omega }
  have hc := Fintype.card_congr e
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hc; omega

/-- Embedding of lower-triangular index pairs `(r, c)` ($c \le r < \lfloor (n - 1) / 2 \rfloor$)
sending `(r, c)` to the $(n - 3)$-simplex omitting `n - 2 - 2 * r` and `n - 1 - 2 * c`. -/
def initialPairEmbed {n : ℕ} (hn : 2 ≤ n) :
    {p : Fin ((n - 1) / 2) × Fin ((n - 1) / 2) // p.2 ≤ p.1} ↪ Simplex n where
  toFun p := simplexOmitting hn ⟨n - 2 - 2 * p.1.1.val, by have := p.1.1.isLt; omega⟩
    ⟨n - 1 - 2 * p.1.2.val, by have := p.1.2.isLt; omega⟩
    (by have : p.1.2.val ≤ p.1.1.val := p.2; have := p.1.1.isLt
        intro heq; have hv := congr_arg Fin.val heq; dsimp at hv; omega)
  inj' := by
    rintro ⟨⟨r₁, c₁⟩, h₁⟩ ⟨⟨r₂, c₂⟩, h₂⟩ heq
    have : c₁.val ≤ r₁.val := h₁; have : c₂.val ≤ r₂.val := h₂
    have := r₁.isLt; have := r₂.isLt; have := c₁.isLt; have := c₂.isLt
    have hlt₁ : (⟨n - 2 - 2 * r₁.val, by omega⟩ : Fin n) < ⟨n - 1 - 2 * c₁.val, by omega⟩ := by
      rw [Fin.lt_def]; dsimp; omega
    have hlt₂ : (⟨n - 2 - 2 * r₂.val, by omega⟩ : Fin n) < ⟨n - 1 - 2 * c₂.val, by omega⟩ := by
      rw [Fin.lt_def]; dsimp; omega
    obtain ⟨ha, hb⟩ := (simplexOmitting_eq_iff_of_lt hn hlt₁ hlt₂).mp heq
    have hva := congr_arg Fin.val ha; have hvb := congr_arg Fin.val hb
    dsimp at hva hvb; ext <;> dsimp <;> omega

/-- The initial triangulation of the $n$-gon. -/
def initialTriangulation (n : ℕ) : Finset (Simplex n) :=
  if hn : 2 ≤ n then Finset.univ.map (initialPairEmbed hn) else ∅
theorem initialTriangulation_def (n : ℕ) : initialTriangulation n =
    if hn : 2 ≤ n then Finset.univ.map (initialPairEmbed hn) else ∅ := rfl

/-- Parity-order characterization of `initialTriangulation n` ($2 \le n$). -/
theorem mem_initialTriangulation_iff {n : ℕ} (hn : 2 ≤ n) {s : Simplex n} :
    s ∈ initialTriangulation n ↔
      ∃ a b : Fin n, ∃ hab : a ≠ b, s = simplexOmitting hn a b hab ∧
        a < b ∧ 1 ≤ (a : ℕ) ∧ (a : ℕ) % 2 = n % 2 ∧ (b : ℕ) % 2 = (n - 1) % 2 := by
  simp only [initialTriangulation_def, hn, ↓reduceDIte, Finset.mem_map]; constructor
  · rintro ⟨⟨⟨r, c⟩, hcr⟩, -, rfl⟩; have : c.val ≤ r.val := hcr; have := r.isLt; have := c.isLt
    let a : Fin n := ⟨n - 2 - 2 * r.val, by omega⟩; let b : Fin n := ⟨n - 1 - 2 * c.val, by omega⟩
    have hab : a < b := by rw [Fin.lt_def]; dsimp [a, b]; omega
    exact ⟨a, b, hab.ne, rfl, hab, by dsimp [a]; omega, by dsimp [a]; omega, by dsimp [b]; omega⟩
  · rintro ⟨a, b, hab, rfl, hlt, ha1, hap, hbp⟩; have : a.val < b.val := hlt; have := b.isLt
    let r : Fin ((n - 1) / 2) := ⟨(n - 2 - a.val) / 2, by omega⟩
    let c : Fin ((n - 1) / 2) := ⟨(n - 1 - b.val) / 2, by omega⟩
    refine ⟨⟨(r, c), by rw [Fin.le_def]; dsimp [r, c]; omega⟩, Finset.mem_univ _, ?_⟩
    have hlt' : (⟨n - 2 - 2 * r.val, by have := r.isLt; omega⟩ : Fin n) <
        ⟨n - 1 - 2 * c.val, by have := c.isLt; omega⟩ := by rw [Fin.lt_def]; dsimp [r, c]; omega
    exact (simplexOmitting_eq_iff_of_lt hn hlt' hlt).mpr
      ⟨by ext; dsimp [r]; omega, by ext; dsimp [c]; omega⟩
@[simp, grind =] theorem simplexOmitting_mem_initialTriangulation_iff {n : ℕ} (hn : 2 ≤ n)
    {a b : Fin n} (hab : a < b) :
    simplexOmitting hn a b hab.ne ∈ initialTriangulation n ↔
      1 ≤ (a : ℕ) ∧ (a : ℕ) % 2 = n % 2 ∧ (b : ℕ) % 2 = (n - 1) % 2 := by
  rw [mem_initialTriangulation_iff hn]
  exact ⟨fun ⟨_, _, _, heq, hlt', h⟩ ↦ by
      obtain ⟨rfl, rfl⟩ := (simplexOmitting_eq_iff_of_lt hn hab hlt').mp heq; exact h,
    fun ⟨ha1, hap, hbp⟩ ↦ ⟨a, b, hab.ne, rfl, hab, ha1, hap, hbp⟩⟩

/-- Exact cardinality of `initialTriangulation n` ($2 \le n$). -/
theorem card_initialTriangulation {n : ℕ} (hn : 2 ≤ n) :
    (initialTriangulation n).card = ((n - 1) / 2) * ((n - 1) / 2 + 1) / 2 := by
  simp only [initialTriangulation_def, hn, ↓reduceDIte, Finset.card_map, Finset.card_univ,
    card_lowerTriangular]

/-- Parity predicate on ordered omitted vertex pairs `a < b` of `finalTriangulation n`. -/
abbrev isFinalOmittedPair {n : ℕ} (a b : Fin n) : Prop :=
  ((a : ℕ) = 0 ∧ (b : ℕ) % 2 = 1) ∨ (1 ≤ (a : ℕ) ∧ (a : ℕ) % 2 = (n - 1) % 2 ∧ (b : ℕ) % 2 = n % 2)

/-- The terminal triangulation of the $n$-gon reached by both sides of the polygon equation. -/
def finalTriangulation (n : ℕ) : Finset (Simplex n) :=
  if hn : 2 ≤ n then
    ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦
      p.1 < p.2 ∧ isFinalOmittedPair p.1 p.2).attach.image
      fun p ↦ simplexOmitting hn p.1.1 p.1.2 (Finset.mem_filter.mp p.2).2.1.ne
  else ∅
theorem finalTriangulation_def (n : ℕ) : finalTriangulation n =
    if hn : 2 ≤ n then
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦
        p.1 < p.2 ∧ isFinalOmittedPair p.1 p.2).attach.image
        fun p ↦ simplexOmitting hn p.1.1 p.1.2 (Finset.mem_filter.mp p.2).2.1.ne
    else ∅ := rfl

/-- Parity-order characterization of `finalTriangulation n` ($2 \le n$). -/
theorem mem_finalTriangulation_iff {n : ℕ} (hn : 2 ≤ n) {s : Simplex n} : s ∈ finalTriangulation n ↔
    ∃ a b : Fin n, ∃ hab : a ≠ b, s = simplexOmitting hn a b hab ∧
      a < b ∧ isFinalOmittedPair a b := by
  simp only [finalTriangulation_def, hn, ↓reduceDIte, Finset.mem_image, Finset.mem_attach,
    true_and, Subtype.exists, Finset.mem_filter, Finset.mem_univ, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨hlt, hp⟩, hs⟩ ↦ ⟨a, b, hlt.ne, hs.symm, hlt, hp⟩,
    fun ⟨a, b, _, hs, hlt, hp⟩ ↦ ⟨a, b, ⟨hlt, hp⟩, hs.symm⟩⟩

@[simp, grind =] theorem simplexOmitting_mem_finalTriangulation_iff {n : ℕ} (hn : 2 ≤ n)
    {a b : Fin n} (hab : a < b) :
    simplexOmitting hn a b hab.ne ∈ finalTriangulation n ↔ isFinalOmittedPair a b := by
  rw [mem_finalTriangulation_iff hn]
  exact ⟨fun ⟨_, _, _, heq, hlt', hpar⟩ ↦ by
      obtain ⟨rfl, rfl⟩ := (simplexOmitting_eq_iff_of_lt hn hab hlt').mp heq; exact hpar,
    fun hpar ↦ ⟨a, b, hab.ne, rfl, hab, hpar⟩⟩

/-! ### 4. Bundled Pachner moves and bistellar flips -/

/-- Family of $(n - 3)$-simplices omitting a fixed vertex `q` and a second vertex in `S`. -/
def omitStar {n : ℕ} (hn : 2 ≤ n) (q : Fin n) (S : Finset (Fin n)) (hq : q ∉ S) :
    Finset (Simplex n) :=
  S.attach.map ⟨fun x ↦ simplexOmitting hn q x.1 (fun h ↦ hq (h ▸ x.2)),
    fun _ _ h ↦ Subtype.ext ((simplexOmitting_inj_right hn _ _).mp h)⟩

@[simp, grind =] theorem mem_omitStar_iff {n : ℕ} (hn : 2 ≤ n) {q : Fin n} {S : Finset (Fin n)}
    (hq : q ∉ S) {s : Simplex n} :
    s ∈ omitStar hn q S hq ↔ ∃ x ∈ S, ∃ hqx : q ≠ x, s = simplexOmitting hn q x hqx := by
  simp only [omitStar, Finset.mem_map]
  exact ⟨fun ⟨⟨x, hx⟩, _, hs⟩ ↦ ⟨x, hx, fun h ↦ hq (h ▸ hx), hs.symm⟩,
    fun ⟨x, hx, _, hs⟩ ↦ ⟨⟨x, hx⟩, Finset.mem_attach _ _, hs.symm⟩⟩
@[simp, grind =] theorem card_omitStar {n : ℕ} (hn : 2 ≤ n) (q : Fin n) (S : Finset (Fin n))
    (hq : q ∉ S) : (omitStar hn q S hq).card = S.card := by simp [omitStar]

private lemma image_val_omitStar {n : ℕ} (hn : 2 ≤ n) {q : Fin n} {A B : Finset (Fin n)}
    (hu : A ∪ B = Finset.univ.erase q) (hd : Disjoint A B) (hqB : q ∉ B) :
    (omitStar hn q B hqB).image Subtype.val = B.image (fun x ↦ A ∪ B.erase x) := by
  have hcoe : ∀ {x : Fin n} (hx : x ∈ B) (hqx : q ≠ x),
      (simplexOmitting hn q x hqx : Finset (Fin n)) = A ∪ B.erase x := fun {x} hx hqx ↦ by
    ext z; have huz := Finset.ext_iff.mp hu z; rw [Finset.mem_union, Finset.mem_erase] at huz
    change z ∈ ({q, x} : Finset (Fin n))ᶜ ↔ z ∈ A ∪ B.erase x
    rw [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_union,
      Finset.mem_erase]
    exact ⟨fun ⟨hzq, hzx⟩ ↦ (huz.mpr ⟨hzq, Finset.mem_univ z⟩).imp id (fun h ↦ ⟨hzx, h⟩),
      fun h ↦ h.elim
        (fun hA ↦ ⟨(huz.mp (.inl hA)).1, fun e ↦ Finset.disjoint_left.mp hd hA (e ▸ hx)⟩)
        (fun ⟨hzx, hB⟩ ↦ ⟨(huz.mp (.inr hB)).1, hzx⟩)⟩
  ext φ; simp only [Finset.mem_image, mem_omitStar_iff]
  constructor
  · rintro ⟨_, ⟨x, hx, hqx, rfl⟩, rfl⟩; exact ⟨x, hx, (hcoe hx hqx).symm⟩
  · rintro ⟨x, hx, rfl⟩
    have hqx : q ≠ x := fun h ↦ hqB (h ▸ hx)
    exact ⟨simplexOmitting hn q x hqx, ⟨x, hx, hqx, rfl⟩, hcoe hx hqx⟩

/-- An elementary Pachner move on an $(n - 1)$-gon inside `Fin n` omitting vertex `q`, specified
by partitioning `Finset.univ.erase q` into `beforeVerts` and `afterVerts`. -/
@[ext]
structure PachnerMove (n : ℕ) where
  /-- The single vertex of `Fin n` not involved in the $(n - 1)$-gon of the Pachner move. -/
  q : Fin n
  /-- The `(n - 1) / 2` vertices paired with `q` as omitted pairs of the input simplices. -/
  beforeVerts : Set.powersetCard (Fin n) ((n - 1) / 2)
  /-- The `n / 2` vertices paired with `q` as omitted pairs of the output simplices. -/
  afterVerts : Set.powersetCard (Fin n) (n / 2)
  /-- The excluded vertex `q` does not belong to `beforeVerts`. -/
  hq_before : q ∉ beforeVerts
  /-- The excluded vertex `q` does not belong to `afterVerts`. -/
  hq_after : q ∉ afterVerts
  /-- `beforeVerts` and `afterVerts` are disjoint subsets of `Fin n`. -/
  hdisj : Disjoint beforeVerts.val afterVerts.val

namespace PachnerMove

/-- Together, `beforeVerts` and `afterVerts` partition `Finset.univ.erase m.q`. -/
theorem union_beforeVerts_afterVerts_eq_erase_q {n : ℕ} (m : PachnerMove n) :
    m.beforeVerts.val ∪ m.afterVerts.val = Finset.univ.erase m.q := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx; rw [Finset.mem_erase]
    exact (Finset.mem_union.mp hx).elim (fun h ↦ ⟨fun e ↦ m.hq_before (e ▸ h), Finset.mem_univ x⟩)
      (fun h ↦ ⟨fun e ↦ m.hq_after (e ▸ h), Finset.mem_univ x⟩)
  · rw [Finset.card_union_of_disjoint m.hdisj, m.beforeVerts.prop, m.afterVerts.prop,
      Finset.card_erase_of_mem (Finset.mem_univ m.q), Finset.card_univ, Fintype.card_fin]
    have := m.q.pos; omega

@[simp, grind =] theorem mem_afterVerts_iff {n : ℕ} (m : PachnerMove n) {x : Fin n} :
    x ∈ m.afterVerts ↔ x ≠ m.q ∧ x ∉ m.beforeVerts := by
  have hu := Finset.ext_iff.mp m.union_beforeVerts_afterVerts_eq_erase_q x
  rw [Finset.mem_union, Finset.mem_erase] at hu
  change x ∈ m.afterVerts.val ↔ x ≠ m.q ∧ x ∉ m.beforeVerts.val
  exact ⟨fun hxa ↦ ⟨(hu.mp (.inr hxa)).1, Finset.disjoint_right.mp m.hdisj hxa⟩,
    fun ⟨hxq, hxb⟩ ↦ (hu.mpr ⟨hxq, Finset.mem_univ x⟩).resolve_left hxb⟩

/-- Strictly increasing enumeration `Fin ((n - 1) / 2) ↪o Fin n` of `m.beforeVerts`. -/
noncomputable def bEnum {n : ℕ} (m : PachnerMove n) : Fin ((n - 1) / 2) ↪o Fin n :=
  Set.powersetCard.ofFinEmbEquiv.symm m.beforeVerts
theorem bEnum_def {n : ℕ} (m : PachnerMove n) :
    m.bEnum = Set.powersetCard.ofFinEmbEquiv.symm m.beforeVerts := rfl
@[simp] theorem bEnum_mem_beforeVerts {n : ℕ} (m : PachnerMove n) (j : Fin ((n - 1) / 2)) :
    m.bEnum j ∈ m.beforeVerts :=
  (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem m.beforeVerts _).mp ⟨j, rfl⟩
@[simp] theorem bEnum_ne_q {n : ℕ} (m : PachnerMove n) (j : Fin ((n - 1) / 2)) :
    m.bEnum j ≠ m.q := fun h ↦ m.hq_before (h ▸ m.bEnum_mem_beforeVerts j)

/-- Strictly increasing enumeration `Fin (n / 2) ↪o Fin n` of `m.afterVerts`. -/
noncomputable def cEnum {n : ℕ} (m : PachnerMove n) : Fin (n / 2) ↪o Fin n :=
  Set.powersetCard.ofFinEmbEquiv.symm m.afterVerts
theorem cEnum_def {n : ℕ} (m : PachnerMove n) :
    m.cEnum = Set.powersetCard.ofFinEmbEquiv.symm m.afterVerts := rfl
theorem cEnum_mem_afterVerts {n : ℕ} (m : PachnerMove n) (i : Fin (n / 2)) :
    m.cEnum i ∈ m.afterVerts :=
  (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem m.afterVerts _).mp ⟨i, rfl⟩
@[simp] theorem cEnum_ne_q {n : ℕ} (m : PachnerMove n) (i : Fin (n / 2)) :
    m.cEnum i ≠ m.q := fun h ↦ m.hq_after (h ▸ m.cEnum_mem_afterVerts i)
@[simp] theorem cEnum_ne_bEnum {n : ℕ} (m : PachnerMove n) (i : Fin (n / 2))
    (j : Fin ((n - 1) / 2)) : m.cEnum i ≠ m.bEnum j :=
  fun h ↦ (m.mem_afterVerts_iff.mp (m.cEnum_mem_afterVerts i)).2 (h ▸ m.bEnum_mem_beforeVerts j)

/-- The $j$-th input $(n - 3)$-simplex of `m`, omitting `m.q` and `m.bEnum j.rev`. -/
noncomputable def inSimplex {n : ℕ} (m : PachnerMove n) (hn : 2 ≤ n)
    (j : Fin ((n - 1) / 2)) : Simplex n :=
  simplexOmitting hn m.q (m.bEnum j.rev) (m.bEnum_ne_q j.rev).symm
theorem inSimplex_def {n : ℕ} (m : PachnerMove n) (hn : 2 ≤ n) (j : Fin ((n - 1) / 2)) :
    m.inSimplex hn j = simplexOmitting hn m.q (m.bEnum j.rev) (m.bEnum_ne_q j.rev).symm := rfl
@[simp, grind =] theorem mem_inSimplex_iff {n : ℕ} (m : PachnerMove n) (hn : 2 ≤ n)
    {j : Fin ((n - 1) / 2)} {x : Fin n} :
    x ∈ m.inSimplex hn j ↔ x ≠ m.q ∧ x ≠ m.bEnum j.rev := mem_simplexOmitting_iff hn _

/-- `PachnerMove.inSimplex` lists the input simplices in strictly increasing lexicographical
order. -/
theorem strictMono_simplexLexKey_inSimplex {n : ℕ} (m : PachnerMove n) (hn : 2 ≤ n) :
    StrictMono (fun j : Fin ((n - 1) / 2) ↦ simplexLexKey (m.inSimplex hn j)) :=
  fun j₁ j₂ hj ↦
    (simplexLexKey_simplexOmitting_lt_iff hn m.q (m.bEnum j₁.rev) (m.bEnum j₂.rev)
      (m.bEnum_ne_q j₁.rev) (m.bEnum_ne_q j₂.rev)).mpr (m.bEnum.strictMono (Fin.rev_lt_rev.mpr hj))

/-- The $i$-th output $(n - 3)$-simplex of `m`, omitting `m.q` and `m.cEnum i.rev`. -/
noncomputable def outSimplex {n : ℕ} (m : PachnerMove n) (hn : 2 ≤ n)
    (i : Fin (n / 2)) : Simplex n :=
  simplexOmitting hn m.q (m.cEnum i.rev) (m.cEnum_ne_q i.rev).symm
theorem outSimplex_def {n : ℕ} (m : PachnerMove n) (hn : 2 ≤ n) (i : Fin (n / 2)) :
    m.outSimplex hn i = simplexOmitting hn m.q (m.cEnum i.rev) (m.cEnum_ne_q i.rev).symm := rfl
@[simp, grind =] theorem mem_outSimplex_iff {n : ℕ} (m : PachnerMove n) (hn : 2 ≤ n)
    {i : Fin (n / 2)} {x : Fin n} :
    x ∈ m.outSimplex hn i ↔ x ≠ m.q ∧ x ≠ m.cEnum i.rev := mem_simplexOmitting_iff hn _

/-- `PachnerMove.outSimplex` lists the output simplices in strictly increasing lexicographical
order. -/
theorem strictMono_simplexLexKey_outSimplex {n : ℕ} (m : PachnerMove n) (hn : 2 ≤ n) :
    StrictMono (fun i : Fin (n / 2) ↦ simplexLexKey (m.outSimplex hn i)) :=
  fun i₁ i₂ hi ↦
    (simplexLexKey_simplexOmitting_lt_iff hn m.q (m.cEnum i₁.rev) (m.cEnum i₂.rev)
      (m.cEnum_ne_q i₁.rev) (m.cEnum_ne_q i₂.rev)).mpr (m.cEnum.strictMono (Fin.rev_lt_rev.mpr hi))

/-- Finite set of the `(n - 1) / 2` input $(n - 3)$-simplices replaced by `m`. -/
def inFinset {n : ℕ} (m : PachnerMove n) (hn : 2 ≤ n) : Finset (Simplex n) :=
  omitStar hn m.q m.beforeVerts.val m.hq_before
theorem inFinset_def {n : ℕ} (m : PachnerMove n) (hn : 2 ≤ n) :
    m.inFinset hn = omitStar hn m.q m.beforeVerts.val m.hq_before := rfl
@[simp, grind =] theorem mem_inFinset_iff {n : ℕ} (m : PachnerMove n) (hn : 2 ≤ n)
    {s : Simplex n} : s ∈ m.inFinset hn ↔
      ∃ b ∈ m.beforeVerts, ∃ hb : m.q ≠ b, s = simplexOmitting hn m.q b hb :=
  mem_omitStar_iff hn m.hq_before
theorem inSimplex_mem_inFinset {n : ℕ} (m : PachnerMove n) (hn : 2 ≤ n)
    (j : Fin ((n - 1) / 2)) : m.inSimplex hn j ∈ m.inFinset hn :=
  (m.mem_inFinset_iff hn).mpr ⟨m.bEnum j.rev, m.bEnum_mem_beforeVerts _, _, rfl⟩
@[simp, grind =] theorem card_inFinset {n : ℕ} (m : PachnerMove n) (hn : 2 ≤ n) :
    (m.inFinset hn).card = (n - 1) / 2 := (card_omitStar hn _ _ _).trans m.beforeVerts.prop

/-- Finite set of the `n / 2` output $(n - 3)$-simplices produced by `m`. -/
def outFinset {n : ℕ} (m : PachnerMove n) (hn : 2 ≤ n) : Finset (Simplex n) :=
  omitStar hn m.q m.afterVerts.val m.hq_after
theorem outFinset_def {n : ℕ} (m : PachnerMove n) (hn : 2 ≤ n) :
    m.outFinset hn = omitStar hn m.q m.afterVerts.val m.hq_after := rfl
@[simp, grind =] theorem mem_outFinset_iff {n : ℕ} (m : PachnerMove n) (hn : 2 ≤ n)
    {s : Simplex n} : s ∈ m.outFinset hn ↔
      ∃ c ∈ m.afterVerts, ∃ hc : m.q ≠ c, s = simplexOmitting hn m.q c hc :=
  mem_omitStar_iff hn m.hq_after
theorem outSimplex_mem_outFinset {n : ℕ} (m : PachnerMove n) (hn : 2 ≤ n)
    (i : Fin (n / 2)) : m.outSimplex hn i ∈ m.outFinset hn :=
  (m.mem_outFinset_iff hn).mpr ⟨m.cEnum i.rev, m.cEnum_mem_afterVerts _, _, rfl⟩
@[simp, grind =] theorem card_outFinset {n : ℕ} (m : PachnerMove n) (hn : 2 ≤ n) :
    (m.outFinset hn).card = n / 2 := (card_omitStar hn _ _ _).trans m.afterVerts.prop

/-- The input and output simplex sets of a Pachner move are disjoint. -/
theorem disjoint_inFinset_outFinset {n : ℕ} (m : PachnerMove n) (hn : 2 ≤ n) :
    Disjoint (m.inFinset hn) (m.outFinset hn) := by
  rw [Finset.disjoint_left]; intro s hsin hsout
  obtain ⟨b, hb, hqb, rfl⟩ := (m.mem_inFinset_iff hn).mp hsin
  obtain ⟨c, hc, hqc, heq⟩ := (m.mem_outFinset_iff hn).mp hsout
  exact Finset.disjoint_left.mp m.hdisj hb (((simplexOmitting_inj_right hn hqb hqc).mp heq) ▸ hc)

/-- Applicability of `m` to a triangulation `T`. -/
def IsApplicable {n : ℕ} (m : PachnerMove n) (hn : 2 ≤ n) (T : Finset (Simplex n)) : Prop :=
  m.inFinset hn ⊆ T ∧ Disjoint T (m.outFinset hn)
theorem isApplicable_def {n : ℕ} (m : PachnerMove n) (hn : 2 ≤ n) (T : Finset (Simplex n)) :
    m.IsApplicable hn T = (m.inFinset hn ⊆ T ∧ Disjoint T (m.outFinset hn)) := rfl
@[simp, grind =] theorem isApplicable_iff {n : ℕ} (m : PachnerMove n) (hn : 2 ≤ n)
    {T : Finset (Simplex n)} :
    m.IsApplicable hn T ↔ m.inFinset hn ⊆ T ∧ Disjoint T (m.outFinset hn) := .rfl

/-- Result of applying `m` to `T`: replace `m.inFinset hn` by `m.outFinset hn`. -/
def apply {n : ℕ} (m : PachnerMove n) (hn : 2 ≤ n) (T : Finset (Simplex n)) :
    Finset (Simplex n) := (T \ m.inFinset hn) ∪ m.outFinset hn
theorem apply_def {n : ℕ} (m : PachnerMove n) (hn : 2 ≤ n) (T : Finset (Simplex n)) :
    m.apply hn T = (T \ m.inFinset hn) ∪ m.outFinset hn := rfl
@[simp, grind =] theorem mem_apply_iff {n : ℕ} (m : PachnerMove n) (hn : 2 ≤ n)
    {T : Finset (Simplex n)} {s : Simplex n} :
    s ∈ m.apply hn T ↔ (s ∈ T ∧ s ∉ m.inFinset hn) ∨ s ∈ m.outFinset hn := by
  rw [apply_def, Finset.mem_union, Finset.mem_sdiff]

/-- Cardinality balance across an applicable Pachner move. -/
theorem card_apply {n : ℕ} (m : PachnerMove n) (hn : 2 ≤ n) {T : Finset (Simplex n)}
    (happ : m.IsApplicable hn T) : (m.apply hn T).card + (n - 1) / 2 = T.card + n / 2 := by
  rw [apply_def, Finset.card_union_of_disjoint (happ.2.mono_left Finset.sdiff_subset),
    Finset.card_sdiff_of_subset happ.1, m.card_inFinset hn, m.card_outFinset hn]
  have hle : (n - 1) / 2 ≤ T.card := m.card_inFinset hn ▸ Finset.card_le_card happ.1; omega

/-- Bistellar flip bridge to
`PreAbstractSimplicialComplex.ofFacetFinset_isCombinatorialSphere_iff_of_flip`. -/
theorem isCombinatorialSphere_triangulationComplex_apply_iff {n d : ℕ} (hn : 3 ≤ n)
    (m : PachnerMove n) {T : Finset (Simplex n)} (happ : m.IsApplicable (by omega) T)
    (hbefore : ∀ s ∈ T, ¬ m.beforeVerts.val ⊆ s.val)
    (hafter : ∀ s ∈ T, m.afterVerts.val ⊆ s.val → m.q ∉ s) :
    (triangulationComplex T).IsCombinatorialSphere d ↔
      (triangulationComplex (m.apply (by omega) T)).IsCombinatorialSphere d := by
  have hn2 : 2 ≤ n := by omega
  let σ : Finset (Fin n) := m.afterVerts.val; let τ : Finset (Fin n) := m.beforeVerts.val
  have hu_στ : σ ∪ τ = Finset.univ.erase m.q :=
    (Finset.union_comm _ _).trans m.union_beforeVerts_afterVerts_eq_erase_q
  have hσ : σ.Nonempty := Finset.card_pos.mp (by rw [m.afterVerts.prop]; omega)
  have hτ : τ.Nonempty := Finset.card_pos.mp (by rw [m.beforeVerts.prop]; omega)
  have hτnot : τ ∉ triangulationComplex T := fun h ↦ by
    obtain ⟨-, s, hsT, hτs⟩ := mem_triangulationComplex_iff.mp h; exact hbefore s hsT hτs
  have hin_img := image_val_omitStar hn2 hu_στ m.hdisj.symm m.hq_before
  have hout_img :=
    image_val_omitStar hn2 m.union_beforeVerts_afterVerts_eq_erase_q m.hdisj m.hq_after
  have hAsub : ∀ x ∈ τ, σ ∪ τ.erase x ∈ T.image Subtype.val := fun x hx ↦
    Finset.image_subset_image happ.1 (hin_img ▸ Finset.mem_image_of_mem _ hx)
  have hstar : ∀ φ ∈ T.image Subtype.val, σ ⊆ φ → ∃ x ∈ τ, φ = σ ∪ τ.erase x := by
    have hmem_τ : ∀ {w : Fin n}, w ≠ m.q → w ∉ σ → w ∈ τ := fun {w} hwq hwσ ↦
      (Finset.mem_union.mp ((Finset.ext_iff.mp m.union_beforeVerts_afterVerts_eq_erase_q w).mpr
        (Finset.mem_erase.mpr ⟨hwq, Finset.mem_univ w⟩))).resolve_right hwσ
    intro φ hφ hσφ; obtain ⟨s, hsT, rfl⟩ := Finset.mem_image.mp hφ
    obtain ⟨u, v, huv, rfl⟩ := exists_lt_simplexOmitting hn2 s
    have hquv : m.q = u ∨ m.q = v := by
      by_contra! hne; exact hafter _ hsT hσφ ((mem_simplexOmitting_iff hn2 huv.ne).mpr hne)
    rcases hquv with rfl | rfl
    · have hv_τ := hmem_τ huv.ne' fun h ↦ ((mem_simplexOmitting_iff hn2 huv.ne).mp (hσφ h)).2 rfl
      obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp (hin_img ▸ Finset.mem_image_of_mem Subtype.val
        ((m.mem_inFinset_iff hn2).mpr ⟨v, hv_τ, huv.ne, rfl⟩))
      exact ⟨x, hx, heq.symm⟩
    · have hu_τ := hmem_τ huv.ne fun h ↦ ((mem_simplexOmitting_iff hn2 huv.ne).mp (hσφ h)).1 rfl
      have hcomm := simplexOmitting_comm hn2 u m.q huv.ne
      obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp (hin_img ▸ Finset.mem_image_of_mem Subtype.val
        ((m.mem_inFinset_iff hn2).mpr ⟨u, hu_τ, huv.ne.symm, hcomm⟩))
      exact ⟨x, hx, heq.symm⟩
  have happ_img : (m.apply hn2 T).image Subtype.val =
      ((T.image Subtype.val) \ τ.image (fun x ↦ σ ∪ τ.erase x)) ∪
        σ.image (fun y ↦ τ ∪ σ.erase y) := by
    rw [apply_def, Finset.image_union, ← hin_img, ← hout_img, ← inFinset_def, ← outFinset_def]
    congr 1; ext φ; simp only [Finset.mem_image, Finset.mem_sdiff]
    constructor
    · rintro ⟨s, ⟨hsT, hsin⟩, rfl⟩
      exact ⟨⟨s, hsT, rfl⟩, fun ⟨s', hs', he⟩ ↦ hsin (Subtype.ext he ▸ hs')⟩
    · rintro ⟨⟨s, hsT, rfl⟩, hnot⟩; exact ⟨s, ⟨hsT, fun hsin ↦ hnot ⟨s, hsin, rfl⟩⟩, rfl⟩
  rw [triangulationComplex_def, triangulationComplex_def, happ_img]
  exact PreAbstractSimplicialComplex.ofFacetFinset_isCombinatorialSphere_iff_of_flip
    hσ hτ m.hdisj.symm hτnot hAsub hstar

end PachnerMove

/-- Sequential left-to-right application of a list `ms` of Pachner moves starting from `T`. -/
def applyMoves {n : ℕ} (hn : 2 ≤ n) (ms : List (PachnerMove n)) (T : Finset (Simplex n)) :
    Finset (Simplex n) := ms.foldl (fun acc m ↦ m.apply hn acc) T
theorem applyMoves_def {n : ℕ} (hn : 2 ≤ n) (ms : List (PachnerMove n))
    (T : Finset (Simplex n)) : applyMoves hn ms T = ms.foldl (fun acc m ↦ m.apply hn acc) T := rfl
@[simp, grind =] theorem applyMoves_nil {n : ℕ} (hn : 2 ≤ n) (T : Finset (Simplex n)) :
    applyMoves hn [] T = T := rfl
@[simp, grind =] theorem applyMoves_cons {n : ℕ} (hn : 2 ≤ n) (m : PachnerMove n)
    (ms : List (PachnerMove n)) (T : Finset (Simplex n)) :
    applyMoves hn (m :: ms) T = applyMoves hn ms (m.apply hn T) := rfl
@[simp, grind =] theorem applyMoves_append {n : ℕ} (hn : 2 ≤ n) (ms₁ ms₂ : List (PachnerMove n))
    (T : Finset (Simplex n)) :
    applyMoves hn (ms₁ ++ ms₂) T = applyMoves hn ms₂ (applyMoves hn ms₁ T) := List.foldl_append

/-- Step-by-step applicability of a sequence `ms` of Pachner moves starting from `T`. -/
def AreApplicable {n : ℕ} (hn : 2 ≤ n) : List (PachnerMove n) → Finset (Simplex n) → Prop
  | [], _ => True
  | m :: ms, T => m.IsApplicable hn T ∧ AreApplicable hn ms (m.apply hn T)
@[simp, grind =] theorem areApplicable_nil {n : ℕ} (hn : 2 ≤ n) (T : Finset (Simplex n)) :
    AreApplicable hn [] T ↔ True := .rfl
@[simp, grind =] theorem areApplicable_cons {n : ℕ} (hn : 2 ≤ n) (m : PachnerMove n)
    (ms : List (PachnerMove n)) (T : Finset (Simplex n)) :
    AreApplicable hn (m :: ms) T ↔
      m.IsApplicable hn T ∧ AreApplicable hn ms (m.apply hn T) := .rfl
@[simp, grind =] theorem areApplicable_append {n : ℕ} (hn : 2 ≤ n) (ms₁ ms₂ : List (PachnerMove n))
    (T : Finset (Simplex n)) :
    AreApplicable hn (ms₁ ++ ms₂) T ↔
      AreApplicable hn ms₁ T ∧ AreApplicable hn ms₂ (applyMoves hn ms₁ T) := by
  induction ms₁ generalizing T with
  | nil => simp
  | cons m ms ih => simp [ih, and_assoc]

/-- Cardinality balance across an applicable sequence of Pachner moves. -/
theorem card_applyMoves {n : ℕ} (hn : 2 ≤ n) {ms : List (PachnerMove n)} {T : Finset (Simplex n)}
    (happ : AreApplicable hn ms T) :
    (applyMoves hn ms T).card + ms.length * ((n - 1) / 2) = T.card + ms.length * (n / 2) := by
  induction ms generalizing T with
  | nil => simp
  | cons m ms ih =>
    simp only [areApplicable_cons] at happ
    have h1 := m.card_apply hn happ.1; have h2 := ih happ.2
    simp only [applyMoves_cons, List.length_cons, Nat.succ_mul]; omega

/-! ### 5. Explicit LHS and RHS Pachner move sequences -/

/-- Construct a `PachnerMove n` from `q` and `beforeVerts` (`q ∉ beforeVerts`). -/
def mkPachnerMove {n : ℕ} (q : Fin n)
    (beforeVerts : Set.powersetCard (Fin n) ((n - 1) / 2)) (hq : q ∉ beforeVerts) :
    PachnerMove n where
  q := q
  beforeVerts := beforeVerts
  afterVerts := Set.powersetCard.ofCard (s := (insert q beforeVerts.val)ᶜ) <| by
    have := q.pos; have hq' : q ∉ beforeVerts.val := hq
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_insert_of_notMem hq', beforeVerts.prop]
    omega
  hq_before := hq
  hq_after := by change q ∉ (insert q beforeVerts.val)ᶜ; simp
  hdisj := by
    rw [Set.powersetCard.val_ofCard, Finset.disjoint_left]; intro x hx hxc; simp [hx] at hxc

/-- Embedding enumerating `beforeVerts` for `pivotMove q`. -/
def pivotBeforeEmb {n : ℕ} (q : Fin n) : Fin ((n - 1) / 2) ↪ Fin n where
  toFun t := ⟨if 2 * t.val + (2 - n % 2) < q.val then 2 * t.val + (2 - n % 2)
    else 2 * t.val + (3 - n % 2), by have := t.isLt; have := q.isLt; split_ifs <;> omega⟩
  inj' _ _ h := by have hv := congr_arg Fin.val h; dsimp at hv; split_ifs at hv <;> ext <;> omega

@[simp] theorem val_pivotBeforeEmb_apply {n : ℕ} (q : Fin n) (t : Fin ((n - 1) / 2)) :
    ((pivotBeforeEmb q t : Fin n) : ℕ) =
      if 2 * t.val + (2 - n % 2) < q.val then 2 * t.val + (2 - n % 2)
      else 2 * t.val + (3 - n % 2) := rfl

/-- Standard elementary Pachner move at pivot vertex `q`. -/
def pivotMove {n : ℕ} (q : Fin n) : PachnerMove n :=
  mkPachnerMove q (Set.powersetCard.ofFinEmb ((n - 1) / 2) (Fin n) (pivotBeforeEmb q)) <| by
    rw [Set.powersetCard.mem_ofFinEmb_iff_mem_range]
    rintro ⟨t, ht⟩; have hv := congr_arg Fin.val ht
    rw [val_pivotBeforeEmb_apply] at hv; split_ifs at hv <;> omega

@[simp, grind =] theorem pivotMove_q {n : ℕ} (q : Fin n) : (pivotMove q).q = q := rfl
@[simp, grind =] theorem mem_beforeVerts_pivotMove_iff {n : ℕ} {q : Fin n} (hq : 1 ≤ (q : ℕ))
    {x : Fin n} : x ∈ (pivotMove q).beforeVerts ↔
      (1 ≤ (x : ℕ) ∧ x < q ∧ (x : ℕ) % 2 = n % 2) ∨ (q < x ∧ (x : ℕ) % 2 = (n - 1) % 2) := by
  rw [show (pivotMove q).beforeVerts =
      Set.powersetCard.ofFinEmb ((n - 1) / 2) (Fin n) (pivotBeforeEmb q) from rfl,
    Set.powersetCard.mem_ofFinEmb_iff_mem_range]
  constructor
  · rintro ⟨t, rfl⟩; have := t.isLt; rw [Fin.lt_def, Fin.lt_def]
    simp only [val_pivotBeforeEmb_apply]; split_ifs <;> omega
  · rintro (⟨hx1, hxq, hxp⟩ | ⟨hqx, hxp⟩)
    · have : x.val < q.val := hxq; have := q.isLt
      exact ⟨⟨(x.val - (2 - n % 2)) / 2, by omega⟩,
        by ext; rw [val_pivotBeforeEmb_apply]; dsimp; split_ifs <;> omega⟩
    · have : q.val < x.val := hqx; have := x.isLt
      exact ⟨⟨(x.val - (3 - n % 2)) / 2, by omega⟩,
        by ext; rw [val_pivotBeforeEmb_apply]; dsimp; split_ifs <;> omega⟩

/-- Embedding enumerating `beforeVerts` for `zeroMove`. -/
def zeroBeforeEmb {n : ℕ} (hn : 1 ≤ n) : Fin ((n - 1) / 2) ↪ Fin n where
  toFun t := ⟨2 * t.val + 2, by have := t.isLt; omega⟩
  inj' _ _ h := by have hv := congr_arg Fin.val h; dsimp at hv; ext; omega

@[simp] theorem val_zeroBeforeEmb_apply {n : ℕ} (hn : 1 ≤ n) (t : Fin ((n - 1) / 2)) :
    ((zeroBeforeEmb hn t : Fin n) : ℕ) = 2 * t.val + 2 := rfl

/-- Boundary Pachner move at vertex `0 : Fin n` ($1 \le n$). -/
def zeroMove {n : ℕ} (hn : 1 ≤ n) : PachnerMove n :=
  mkPachnerMove ⟨0, hn⟩ (Set.powersetCard.ofFinEmb ((n - 1) / 2) (Fin n) (zeroBeforeEmb hn)) <| by
    rw [Set.powersetCard.mem_ofFinEmb_iff_mem_range]
    rintro ⟨t, ht⟩; have hv := congr_arg Fin.val ht
    change (zeroBeforeEmb hn t : ℕ) = 0 at hv; rw [val_zeroBeforeEmb_apply] at hv; omega

@[simp, grind =] theorem zeroMove_q {n : ℕ} (hn : 1 ≤ n) : (zeroMove hn).q = ⟨0, hn⟩ := rfl
@[simp, grind =] theorem mem_beforeVerts_zeroMove_iff {n : ℕ} (hn : 1 ≤ n) {x : Fin n} :
    x ∈ (zeroMove hn).beforeVerts ↔ 1 ≤ (x : ℕ) ∧ (x : ℕ) % 2 = 0 := by
  rw [show (zeroMove hn).beforeVerts =
      Set.powersetCard.ofFinEmb ((n - 1) / 2) (Fin n) (zeroBeforeEmb hn) from rfl,
    Set.powersetCard.mem_ofFinEmb_iff_mem_range]
  exact ⟨fun ⟨t, ht⟩ ↦ by subst ht; rw [val_zeroBeforeEmb_apply]; omega, fun ⟨hx1, hxp⟩ ↦ by
    have := x.isLt
    exact ⟨⟨(x.val - 2) / 2, by omega⟩, by ext; rw [val_zeroBeforeEmb_apply]; dsimp; omega⟩⟩

/-- Interior pivot moves of `lhsMoves n` at pivots `2 * k + 2 - n % 2`. -/
def lhsPivotMoves (n : ℕ) : List (PachnerMove n) :=
  List.ofFn fun k : Fin ((n - 1) / 2) ↦ pivotMove ⟨2 * k.val + 2 - n % 2, by have := k.isLt; omega⟩
/-- Left-hand sequence of Pachner moves in the $n$-gon equation in sequential application order. -/
def lhsMoves (n : ℕ) : List (PachnerMove n) :=
  if hn : 2 ≤ n then
    if n % 2 = 1 then lhsPivotMoves n else lhsPivotMoves n ++ [zeroMove (by omega)]
  else []
theorem lhsMoves_def (n : ℕ) : lhsMoves n = if hn : 2 ≤ n then
    if n % 2 = 1 then lhsPivotMoves n else lhsPivotMoves n ++ [zeroMove (by omega)] else [] := rfl

/-- Interior pivot moves of `rhsMoves n` at pivots `n - 1 - 2 * k`. -/
def rhsPivotMoves (n : ℕ) : List (PachnerMove n) :=
  List.ofFn fun k : Fin (n / 2) ↦ pivotMove ⟨n - 1 - 2 * k.val, by have := k.isLt; omega⟩
/-- Right-hand sequence of Pachner moves in the $n$-gon equation in sequential application order. -/
def rhsMoves (n : ℕ) : List (PachnerMove n) :=
  if hn : 2 ≤ n then
    if n % 2 = 1 then rhsPivotMoves n ++ [zeroMove (by omega)] else rhsPivotMoves n
  else []
theorem rhsMoves_def (n : ℕ) : rhsMoves n = if hn : 2 ≤ n then
    if n % 2 = 1 then rhsPivotMoves n ++ [zeroMove (by omega)] else rhsPivotMoves n else [] := rfl

@[simp, grind =] theorem length_lhsMoves {n : ℕ} (hn : 2 ≤ n) : (lhsMoves n).length = n / 2 := by
  simp only [lhsMoves_def, hn, ↓reduceDIte]; split_ifs <;> simp [lhsPivotMoves] <;> omega
@[simp, grind =] theorem length_rhsMoves {n : ℕ} (hn : 2 ≤ n) :
    (rhsMoves n).length = (n + 1) / 2 := by
  simp only [rhsMoves_def, hn, ↓reduceDIte]; split_ifs <;> simp [rhsPivotMoves] <;> omega

private noncomputable def stageOfPred {n : ℕ} (hn : 2 ≤ n) (P : Fin n → Fin n → Prop) :
    Finset (Simplex n) := by
  classical
  exact Finset.univ.filter fun s ↦
    ∃ a b : Fin n, ∃ hab : a < b, s = simplexOmitting hn a b hab.ne ∧ P a b

private lemma simplexOmitting_mem_stageOfPred_iff {n : ℕ} (hn : 2 ≤ n)
    {P : Fin n → Fin n → Prop} {a b : Fin n} (hab : a < b) :
    simplexOmitting hn a b hab.ne ∈ stageOfPred hn P ↔ P a b := by
  classical
  simp only [stageOfPred, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, _, hab', heq, hp⟩ ↦ by
      obtain ⟨rfl, rfl⟩ := (simplexOmitting_eq_iff_of_lt hn hab hab').mp heq; exact hp,
    fun hp ↦ ⟨a, b, hab, rfl, hp⟩⟩

private lemma simplexOmitting_mem_star_iff_of_lt {n : ℕ} (hn : 2 ≤ n) (q : Fin n)
    {S : Finset (Fin n)} (hqS : q ∉ S) {a b : Fin n} (hab : a < b) :
    (∃ x ∈ S, ∃ hqx : q ≠ x, simplexOmitting hn a b hab.ne = simplexOmitting hn q x hqx) ↔
      (a = q ∧ b ∈ S) ∨ (b = q ∧ a ∈ S) := by
  constructor
  · rintro ⟨x, hx, hqx, heq⟩
    rcases lt_or_gt_of_ne hqx with hlt | hgt
    · obtain ⟨rfl, rfl⟩ := (simplexOmitting_eq_iff_of_lt hn hab hlt).mp heq; exact .inl ⟨rfl, hx⟩
    · obtain ⟨rfl, rfl⟩ := (simplexOmitting_eq_iff_of_lt hn hab hgt).mp
        (heq.trans (simplexOmitting_comm hn q x hqx)); exact .inr ⟨rfl, hx⟩
  · rintro (⟨rfl, hb⟩ | ⟨rfl, ha⟩)
    · exact ⟨b, hb, fun h ↦ hqS (h ▸ hb), rfl⟩
    · exact ⟨a, ha, fun h ↦ hqS (h ▸ ha), simplexOmitting_comm hn a b hab.ne⟩

private lemma stage_flip {n : ℕ} (hn : 2 ≤ n) (mv : PachnerMove n)
    {P₁ P₂ : Fin n → Fin n → Prop}
    (h_ql : ∀ b : Fin n, mv.q < b →
      (P₁ mv.q b ↔ b ∈ mv.beforeVerts) ∧ (P₂ mv.q b ↔ b ∉ mv.beforeVerts))
    (h_qr : ∀ a : Fin n, a < mv.q →
      (P₁ a mv.q ↔ a ∈ mv.beforeVerts) ∧ (P₂ a mv.q ↔ a ∉ mv.beforeVerts))
    (h_fix : ∀ a b : Fin n, a < b → a ≠ mv.q → b ≠ mv.q → (P₁ a b ↔ P₂ a b)) :
    mv.IsApplicable hn (stageOfPred hn P₁) ∧
      mv.apply hn (stageOfPred hn P₁) = stageOfPred hn P₂ := by
  have hin : ∀ {a b : Fin n} (hab : a < b),
      simplexOmitting hn a b hab.ne ∈ mv.inFinset hn ↔
        (a = mv.q ∧ b ∈ mv.beforeVerts) ∨ (b = mv.q ∧ a ∈ mv.beforeVerts) := fun hab ↦
    (mv.mem_inFinset_iff hn).trans (simplexOmitting_mem_star_iff_of_lt hn mv.q mv.hq_before hab)
  have hout : ∀ {a b : Fin n} (hab : a < b),
      simplexOmitting hn a b hab.ne ∈ mv.outFinset hn ↔
        (a = mv.q ∧ b ∈ mv.afterVerts) ∨ (b = mv.q ∧ a ∈ mv.afterVerts) := fun hab ↦
    (mv.mem_outFinset_iff hn).trans (simplexOmitting_mem_star_iff_of_lt hn mv.q mv.hq_after hab)
  refine ⟨⟨fun s hs ↦ ?_, Finset.disjoint_left.mpr fun s hs hsout ↦ ?_⟩, ?_⟩
  · obtain ⟨a, b, hab, rfl⟩ := exists_lt_simplexOmitting hn s
    rw [simplexOmitting_mem_stageOfPred_iff hn hab]
    exact ((hin hab).mp hs).elim (fun ⟨e, hb⟩ ↦ e ▸ (h_ql b (e ▸ hab)).1.mpr hb)
      (fun ⟨e, ha⟩ ↦ e ▸ (h_qr a (e ▸ hab)).1.mpr ha)
  · obtain ⟨a, b, hab, rfl⟩ := exists_lt_simplexOmitting hn s
    have hp₁ := (simplexOmitting_mem_stageOfPred_iff hn hab).mp hs
    rcases (hout hab).mp hsout with ⟨rfl, hb⟩ | ⟨rfl, ha⟩
    · exact (mv.mem_afterVerts_iff.mp hb).2 ((h_ql b hab).1.mp hp₁)
    · exact (mv.mem_afterVerts_iff.mp ha).2 ((h_qr a hab).1.mp hp₁)
  · ext s; obtain ⟨a, b, hab, rfl⟩ := exists_lt_simplexOmitting hn s
    rw [mv.mem_apply_iff hn, simplexOmitting_mem_stageOfPred_iff hn hab,
      simplexOmitting_mem_stageOfPred_iff hn hab, hin hab, hout hab]
    have hma := mv.mem_afterVerts_iff (x := a); have hmb := mv.mem_afterVerts_iff (x := b)
    by_cases haq : a = mv.q
    · have hbq : b ≠ mv.q := haq ▸ hab.ne'; subst haq; have := h_ql b hab; tauto
    · by_cases hbq : b = mv.q
      · subst hbq; have := h_qr a hab; tauto
      · have := h_fix a b hab haq hbq; tauto

private lemma list_ofFn_run {n m : ℕ} (hn : 2 ≤ n) (f : Fin m → PachnerMove n)
    (S : ℕ → Finset (Simplex n)) (h0 : S 0 = initialTriangulation n)
    (hstep : ∀ k (hk : k < m), (f ⟨k, hk⟩).IsApplicable hn (S k) ∧
      (f ⟨k, hk⟩).apply hn (S k) = S (k + 1)) :
    AreApplicable hn (List.ofFn f) (initialTriangulation n) ∧
      applyMoves hn (List.ofFn f) (initialTriangulation n) = S m := by
  suffices ∀ k ≤ m, AreApplicable hn ((List.ofFn f).take k) (initialTriangulation n) ∧
      applyMoves hn ((List.ofFn f).take k) (initialTriangulation n) = S k by
    have htake : (List.ofFn f).take m = List.ofFn f := List.take_of_length_le (by simp)
    simpa [htake] using this m (le_refl m)
  intro k hk; induction k with
  | zero => simp [h0]
  | succ k ih =>
    obtain ⟨ha, he⟩ := ih (by omega)
    have hlen : k < (List.ofFn f).length := by simp; omega
    rw [List.take_add_one, List.getElem?_eq_getElem hlen, Option.toList_some,
      areApplicable_append, applyMoves_append, he, List.getElem_ofFn]
    obtain ⟨hs_a, hs_e⟩ := hstep k (by omega); exact ⟨⟨ha, hs_a, trivial⟩, hs_e⟩

private lemma stageOfPred_final {n : ℕ} (hn : 2 ≤ n) :
    stageOfPred hn isFinalOmittedPair = finalTriangulation n := by
  ext s; obtain ⟨a, b, hab, rfl⟩ := exists_lt_simplexOmitting hn s
  rw [simplexOmitting_mem_stageOfPred_iff hn hab,
    simplexOmitting_mem_finalTriangulation_iff hn hab]

private lemma zeroMove_flip {n : ℕ} (hn : 2 ≤ n) (P : Fin n → Fin n → Prop)
    (h0 : ∀ b : Fin n, 0 < (b : ℕ) → (P ⟨0, by omega⟩ b ↔ 1 ≤ (b : ℕ) ∧ (b : ℕ) % 2 = 0))
    (hpos : ∀ a b : Fin n, (a : ℕ) < b → (a : ℕ) ≠ 0 → (P a b ↔ isFinalOmittedPair a b)) :
    (zeroMove (by omega : 1 ≤ n)).IsApplicable hn (stageOfPred hn P) ∧
      (zeroMove (by omega : 1 ≤ n)).apply hn (stageOfPred hn P) = finalTriangulation n := by
  rw [← stageOfPred_final hn]; have hn1 : 1 ≤ n := by omega
  refine stage_flip hn (zeroMove hn1) (fun b hqb ↦ ?_) (fun a haq ↦ ?_) (fun a b hab haq _ ↦ ?_)
  · simp only [zeroMove_q, mem_beforeVerts_zeroMove_iff hn1, Fin.lt_def] at hqb ⊢
    rw [h0 b hqb]; dsimp [isFinalOmittedPair] at hqb ⊢; omega
  · simp only [zeroMove_q, Fin.lt_def] at haq; omega
  · exact hpos a b hab (Fin.val_ne_of_ne haq)

private def lhsStagePred (n θ : ℕ) (a b : Fin n) : Prop :=
  if (a : ℕ) = 0 then (b : ℕ) < θ ∧ (b : ℕ) % 2 = n % 2
  else ((b : ℕ) < θ ∧ (a : ℕ) % 2 = (n - 1) % 2 ∧ (b : ℕ) % 2 = n % 2) ∨
    ((a : ℕ) < θ ∧ θ ≤ (b : ℕ) ∧ (a : ℕ) % 2 = n % 2 ∧ (b : ℕ) % 2 = n % 2) ∨
    (θ ≤ (a : ℕ) ∧ (a : ℕ) % 2 = n % 2 ∧ (b : ℕ) % 2 = (n - 1) % 2)

private lemma lhsMoves_spec {n : ℕ} (hn : 2 ≤ n) :
    AreApplicable hn (lhsMoves n) (initialTriangulation n) ∧
      applyMoves hn (lhsMoves n) (initialTriangulation n) = finalTriangulation n := by
  have hθ : 2 * ((n - 1) / 2) + 2 - n % 2 = n := by omega
  obtain ⟨happ, heq⟩ := list_ofFn_run hn
    (fun k : Fin ((n - 1) / 2) ↦ pivotMove ⟨2 * k.val + 2 - n % 2, by have := k.isLt; omega⟩)
    (fun k ↦ stageOfPred hn (lhsStagePred n (2 * k + 2 - n % 2)))
    (by ext s; obtain ⟨a, b, hab, rfl⟩ := exists_lt_simplexOmitting hn s
        have : a.val < b.val := hab; rw [simplexOmitting_mem_stageOfPred_iff hn hab,
          simplexOmitting_mem_initialTriangulation_iff hn hab]
        dsimp [lhsStagePred]; split_ifs <;> omega)
    (fun k hk ↦ by
      set θ := 2 * k + 2 - n % 2; rw [show 2 * (k + 1) + 2 - n % 2 = θ + 2 by omega]
      let q : Fin n := ⟨θ, by omega⟩; have hq1 : 1 ≤ (q : ℕ) := by dsimp [q]; omega
      refine stage_flip hn (pivotMove q) (fun b hqb ↦ ?_) (fun a haq ↦ ?_) (fun a b h1 h2 h3 ↦ ?_)
      · simp only [pivotMove_q, mem_beforeVerts_pivotMove_iff hq1, Fin.lt_def] at hqb ⊢
        dsimp [lhsStagePred, q] at hqb ⊢; split_ifs <;> omega
      · simp only [pivotMove_q, mem_beforeVerts_pivotMove_iff hq1, Fin.lt_def] at haq ⊢
        dsimp [lhsStagePred, q] at haq ⊢; split_ifs <;> omega
      · have : a.val < b.val := h1; have : a.val ≠ θ := Fin.val_ne_of_ne h2
        have : b.val ≠ θ := Fin.val_ne_of_ne h3; dsimp [lhsStagePred]; split_ifs <;> omega)
  have heq' : applyMoves hn (lhsPivotMoves n) (initialTriangulation n) =
      stageOfPred hn (lhsStagePred n n) := heq.trans (by rw [hθ])
  simp only [lhsMoves_def, hn, ↓reduceDIte]; split_ifs with hodd
  · refine ⟨happ, heq'.trans ?_⟩; rw [← stageOfPred_final hn]
    ext s; obtain ⟨a, b, hab, rfl⟩ := exists_lt_simplexOmitting hn s
    have : a.val < b.val := hab; have := b.isLt
    rw [simplexOmitting_mem_stageOfPred_iff hn hab, simplexOmitting_mem_stageOfPred_iff hn hab]
    dsimp [lhsStagePred, isFinalOmittedPair]; split_ifs <;> omega
  · rw [areApplicable_append, applyMoves_append, heq']
    obtain ⟨h0a, h0e⟩ := zeroMove_flip hn (lhsStagePred n n)
      (fun b _ ↦ by have := b.isLt; dsimp [lhsStagePred]; omega) (fun a b _ _ ↦ by
        have := b.isLt; dsimp [lhsStagePred, isFinalOmittedPair]; split_ifs <;> omega)
    exact ⟨⟨happ, h0a, trivial⟩, h0e⟩

private def rhsStagePred (n L : ℕ) (a b : Fin n) : Prop :=
  if (a : ℕ) = 0 then L ≤ (b : ℕ) ∧ (b : ℕ) % 2 = (n - 1) % 2
  else ((b : ℕ) < L ∧ (a : ℕ) % 2 = n % 2 ∧ (b : ℕ) % 2 = (n - 1) % 2) ∨
    ((a : ℕ) < L ∧ L ≤ (b : ℕ) ∧ (a : ℕ) % 2 = (n - 1) % 2 ∧ (b : ℕ) % 2 = (n - 1) % 2) ∨
    (L ≤ (a : ℕ) ∧ (a : ℕ) % 2 = (n - 1) % 2 ∧ (b : ℕ) % 2 = n % 2)

private lemma rhsMoves_spec {n : ℕ} (hn : 2 ≤ n) :
    AreApplicable hn (rhsMoves n) (initialTriangulation n) ∧
      applyMoves hn (rhsMoves n) (initialTriangulation n) = finalTriangulation n := by
  have hL : n - 2 * (n / 2) = n % 2 := by omega
  obtain ⟨happ, heq⟩ := list_ofFn_run hn
    (fun k : Fin (n / 2) ↦ pivotMove ⟨n - 1 - 2 * k.val, by have := k.isLt; omega⟩)
    (fun k ↦ stageOfPred hn (rhsStagePred n (n - 2 * k)))
    (by ext s; obtain ⟨a, b, hab, rfl⟩ := exists_lt_simplexOmitting hn s
        have : a.val < b.val := hab; have := b.isLt
        rw [simplexOmitting_mem_stageOfPred_iff hn hab,
          simplexOmitting_mem_initialTriangulation_iff hn hab]
        dsimp [rhsStagePred]; split_ifs <;> omega)
    (fun k hk ↦ by
      set L' := n - 2 * (k + 1); rw [show n - 2 * k = L' + 2 by omega]
      let q : Fin n := ⟨n - 1 - 2 * k, by omega⟩; have hq1 : 1 ≤ (q : ℕ) := by dsimp [q]; omega
      have hqv : (q : ℕ) = L' + 1 := by dsimp [q]; omega
      refine stage_flip hn (pivotMove q) (fun b hqb ↦ ?_) (fun a haq ↦ ?_) (fun a b h1 h2 h3 ↦ ?_)
      · simp only [pivotMove_q, mem_beforeVerts_pivotMove_iff hq1, Fin.lt_def] at hqb ⊢
        dsimp [rhsStagePred] at hqb ⊢; split_ifs <;> omega
      · simp only [pivotMove_q, mem_beforeVerts_pivotMove_iff hq1, Fin.lt_def] at haq ⊢
        dsimp [rhsStagePred] at haq ⊢; split_ifs <;> omega
      · have : a.val < b.val := h1
        have : a.val ≠ L' + 1 := fun h ↦ h2 (Fin.ext (h.trans hqv.symm))
        have : b.val ≠ L' + 1 := fun h ↦ h3 (Fin.ext (h.trans hqv.symm))
        dsimp [rhsStagePred]; split_ifs <;> omega)
  have heq' : applyMoves hn (rhsPivotMoves n) (initialTriangulation n) =
      stageOfPred hn (rhsStagePred n (n % 2)) := heq.trans (by rw [hL])
  simp only [rhsMoves_def, hn, ↓reduceDIte]; split_ifs with hodd
  · rw [hodd] at heq'; rw [areApplicable_append, applyMoves_append, heq']
    obtain ⟨h0a, h0e⟩ := zeroMove_flip hn (rhsStagePred n 1)
      (fun b _ ↦ by dsimp [rhsStagePred]; omega)
      (fun a b _ _ ↦ by dsimp [rhsStagePred, isFinalOmittedPair]; split_ifs <;> omega)
    exact ⟨⟨happ, h0a, trivial⟩, h0e⟩
  · refine ⟨happ, heq'.trans ?_⟩; rw [show n % 2 = 0 by omega, ← stageOfPred_final hn]
    ext s; obtain ⟨a, b, hab, rfl⟩ := exists_lt_simplexOmitting hn s; have : a.val < b.val := hab
    rw [simplexOmitting_mem_stageOfPred_iff hn hab, simplexOmitting_mem_stageOfPred_iff hn hab]
    dsimp [rhsStagePred, isFinalOmittedPair]; split_ifs <;> omega

/-- Exact cardinality of `finalTriangulation n` ($2 \le n$). -/
theorem card_finalTriangulation {n : ℕ} (hn : 2 ≤ n) :
    (finalTriangulation n).card = (n / 2) * (n / 2 + 1) / 2 := by
  obtain ⟨happ, heq⟩ := lhsMoves_spec hn; have hcard := card_applyMoves hn happ
  rw [heq, length_lhsMoves hn, card_initialTriangulation hn] at hcard
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [show 2 * (m + 1) / 2 = m + 1 by omega] at hcard ⊢
    rw [show (2 * (m + 1) - 1) / 2 = m by omega] at hcard
    have hm1 : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
    have hm2 : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
    rw [hm2, Nat.add_mul_div_left _ _ (by positivity)]; omega
  · rw [show (2 * k + 1) / 2 = k by omega] at hcard ⊢
    rw [show (2 * k + 1 - 1) / 2 = k by omega] at hcard; omega

/-- Every move along `lhsMoves n` ($n \ge 5$) is applicable from `initialTriangulation n`. -/
theorem areApplicable_lhsMoves {n : ℕ} (hn : 5 ≤ n) :
    AreApplicable (by omega) (lhsMoves n) (initialTriangulation n) := (lhsMoves_spec (by omega)).1
/-- Applying `lhsMoves n` ($n \ge 5$) to `initialTriangulation n` yields `finalTriangulation n`. -/
theorem applyMoves_lhsMoves {n : ℕ} (hn : 5 ≤ n) :
    applyMoves (by omega) (lhsMoves n) (initialTriangulation n) = finalTriangulation n :=
  (lhsMoves_spec (by omega)).2
/-- Every move along `rhsMoves n` ($n \ge 5$) is applicable from `initialTriangulation n`. -/
theorem areApplicable_rhsMoves {n : ℕ} (hn : 5 ≤ n) :
    AreApplicable (by omega) (rhsMoves n) (initialTriangulation n) := (rhsMoves_spec (by omega)).1
/-- Applying `rhsMoves n` ($n \ge 5$) to `initialTriangulation n` yields `finalTriangulation n`. -/
theorem applyMoves_rhsMoves {n : ℕ} (hn : 5 ≤ n) :
    applyMoves (by omega) (rhsMoves n) (initialTriangulation n) = finalTriangulation n :=
  (rhsMoves_spec (by omega)).2
/-- Combinatorial $n$-gon confluence ($n \ge 5$): `lhsMoves n` and `rhsMoves n` produce the same
terminal triangulation from `initialTriangulation n`. -/
theorem applyMoves_lhsMoves_eq_rhsMoves {n : ℕ} (hn : 5 ≤ n) :
    applyMoves (by omega) (lhsMoves n) (initialTriangulation n) =
      applyMoves (by omega) (rhsMoves n) (initialTriangulation n) := by
  rw [applyMoves_lhsMoves hn, applyMoves_rhsMoves hn]

end Papers.arxiv_2407_07131
