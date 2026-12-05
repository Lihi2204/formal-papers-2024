module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clinton Conley, Colin Jahel, Aristotelis
   Panagiotopoulos, "QUASI-INVARIANT MEASURES CONCENTRATING ON COUNTABLE STRUCTURES",
   arXiv:2408.07454, https://arxiv.org/abs/2408.07454, DOI:
   https://doi.org/10.1017/jsl.2025.10133. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_07454.CompactTranslates
public import Mathlib.ModelTheory.Graph

import Mathlib.Data.Nat.Pairing

/-!
# Examples of Highly Algebraic Countable Graphs

Formalization of the two highly algebraic countable graph examples from Section 5 of
Conley–Jahel–Panagiotopoulos (`arXiv:2408.07454`, *J. Symb. Logic*, DOI
`10.1017/jsl.2025.10133`) under standard Lean axioms, illustrating both branches of the dichotomy
for highly algebraic structures:

1. **Countably many disjoint edges (`omegaEdgesStructure`, `omegaEdgesSpace`)**: the graph on `ℕ`
   whose edge set is `{{2 * k, 2 * k + 1} | k : ℕ}`. It is highly algebraic, realizes the mutual
   algebraicity branch (1) of Lemma 7 (`isHighlyAlgebraic_dichotomy`), refutes branch (2), and is
   neither countably quasi-random nor quasi-random.
2. **Countably many disjoint infinite stars (`omegaStarsStructure`, `omegaStarsNatSpace`)**: the
   graph on `ℕ × ℕ` with `((n₀, n₁), (m₀, m₁))` adjacent iff `n₀ = m₀` and either `n₁ = 0 < m₁` or
   `m₁ = 0 < n₁`. It is highly algebraic, refutes branch (1) (no two distinct elements are
   mutually algebraic), realizes branch (2) both directly and on its `R`-ultrahomogeneous orbit
   completion `OrbitExpanded Language.graph (ℕ × ℕ)`, and fails to be quasi-random.

## Main declarations

- `Papers.arxiv_2408_07454.omegaEdgesStructure`,
  `Papers.arxiv_2408_07454.omegaEdgesStructure_relMap_iff_pair`,
  `Papers.arxiv_2408_07454.omegaEdgesSpace`,
  `Papers.arxiv_2408_07454.omegaEdges_isHighlyAlgebraic`,
  `Papers.arxiv_2408_07454.omegaEdges_dichotomy_branch1`,
  `Papers.arxiv_2408_07454.omegaEdges_not_dichotomy_branch2`,
  `Papers.arxiv_2408_07454.omegaEdges_not_isCountablyQuasiRandom`,
  `Papers.arxiv_2408_07454.omegaEdgesSpace_not_isQuasiRandom`
- `Papers.arxiv_2408_07454.omegaStarsStructure`,
  `Papers.arxiv_2408_07454.omegaStarsSpace`,
  `Papers.arxiv_2408_07454.omegaStarsNatSpace`,
  `Papers.arxiv_2408_07454.omegaStars_isHighlyAlgebraic`,
  `Papers.arxiv_2408_07454.omegaStars_not_dichotomy_branch1`,
  `Papers.arxiv_2408_07454.omegaStars_dichotomy_branch2`,
  `Papers.arxiv_2408_07454.omegaStars_orbitExpanded_isRUltrahomogeneous`,
  `Papers.arxiv_2408_07454.omegaStars_orbitExpanded_isHighlyAlgebraic`,
  `Papers.arxiv_2408_07454.omegaStars_orbitExpanded_not_dichotomy_branch1`,
  `Papers.arxiv_2408_07454.omegaStars_orbitExpanded_dichotomy_branch2`,
  `Papers.arxiv_2408_07454.omegaStars_not_isCountablyQuasiRandom`,
  `Papers.arxiv_2408_07454.omegaStarsNatSpace_isHighlyAlgebraic`,
  `Papers.arxiv_2408_07454.omegaStarsNatSpace_not_isQuasiRandom`

## Source correspondence

- `main.tex` (`arXiv:2408.07454`):
  - Example `\label{Ex:1}` (`main.tex:701-703`): `omegaEdgesStructure`,
    `omegaEdgesStructure_relMap_iff_pair`, `omegaEdgesSpace`, `omegaEdges_isHighlyAlgebraic`,
    `omegaEdges_dichotomy_branch1`, `omegaEdges_not_dichotomy_branch2`,
    `omegaEdges_not_isCountablyQuasiRandom`, `omegaEdgesSpace_not_isQuasiRandom`
  - Example `\label{Ex:2}` (`main.tex:706-708`): `omegaStarsStructure`, `omegaStarsSpace`,
    `omegaStarsNatSpace`, `omegaStars_isHighlyAlgebraic`, `omegaStars_not_dichotomy_branch1`,
    `omegaStars_dichotomy_branch2`, `omegaStars_orbitExpanded_isRUltrahomogeneous`,
    `omegaStars_orbitExpanded_isHighlyAlgebraic`,
    `omegaStars_orbitExpanded_not_dichotomy_branch1`,
    `omegaStars_orbitExpanded_dichotomy_branch2`, `omegaStars_not_isCountablyQuasiRandom`,
    `omegaStarsNatSpace_isHighlyAlgebraic`, `omegaStarsNatSpace_not_isQuasiRandom`
  - Lemma 4 (`\label{L:Ultrahomogeneous}`, `main.tex:151-156`),
    Lemma 7 (`\label{L:aris1.5}`, `main.tex:238-251`), and Theorem 1 (`\label{T:main}`,
    `main.tex:101-103`) applied to both examples.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_07454

open FirstOrder FirstOrder.Language PaperLib.FirstOrder.Language MeasureTheory Set

private lemma countable_graph_relations (n : ℕ) : Countable (Language.graph.Relations n) := by
  have : Finite (Language.graph.Relations n) := Finite.of_subsingleton
  infer_instance

private lemma false_of_infinite_injective {α β : Type*} (hinf : Infinite α)
    {s : Set β} (hs : s.Finite) (f : α → s) (hf : Function.Injective f) : False :=
  @not_finite α hinf (@Finite.of_injective α s hs.to_subtype f hf)

/-! ### Countably Many Disjoint Edges -/

section OmegaEdges

/-- Graph structure on `ℕ` comprising countably many disjoint edges `{2 * k, 2 * k + 1}`. -/
@[instance_reducible]
def omegaEdgesStructure : Language.graph.Structure ℕ where
  funMap f := Empty.elim f
  RelMap
    | .adj, x => x 0 / 2 = x 1 / 2 ∧ x 0 ≠ x 1

/-- Function interpretation of `omegaEdgesStructure` eliminates empty function symbols. -/
theorem omegaEdgesStructure_funMap {n : ℕ} (f : Language.graph.Functions n)
    (x : Fin n → ℕ) :
    @Structure.funMap Language.graph ℕ omegaEdgesStructure n f x = Empty.elim f :=
  Empty.elim f

/-- Adjacency characterization in `omegaEdgesStructure`. -/
@[simp] theorem omegaEdgesStructure_relMap (x : Fin 2 → ℕ) :
    @Structure.RelMap Language.graph ℕ omegaEdgesStructure 2 Language.adj x ↔
      x 0 / 2 = x 1 / 2 ∧ x 0 ≠ x 1 := by
  rfl

/-- Equivalent unordered-pair characterization of adjacency in `omegaEdgesStructure`: two
natural numbers are adjacent iff they form a pair `{2 * k, 2 * k + 1}`. -/
theorem omegaEdgesStructure_relMap_iff_pair (x : Fin 2 → ℕ) :
    @Structure.RelMap Language.graph ℕ omegaEdgesStructure 2 Language.adj x ↔
      ∃ k : ℕ, ({x 0, x 1} : Set ℕ) = {2 * k, 2 * k + 1} := by
  rw [omegaEdgesStructure_relMap]
  constructor
  · rintro ⟨hdiv, hne⟩
    refine ⟨x 0 / 2, ?_⟩
    have hx0 : x 0 = 2 * (x 0 / 2) ∨ x 0 = 2 * (x 0 / 2) + 1 := by omega
    have hx1 : x 1 = 2 * (x 0 / 2) ∨ x 1 = 2 * (x 0 / 2) + 1 := by omega
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hx0 with h0 | h0 <;> rcases hx1 with h1 | h1 <;>
      · rw [h0, h1] at hne ⊢
        omega
  · rintro ⟨k, hk⟩
    have hx0 : x 0 ∈ ({2 * k, 2 * k + 1} : Set ℕ) := hk ▸ Set.mem_insert _ _
    have hx1 : x 1 ∈ ({2 * k, 2 * k + 1} : Set ℕ) :=
      hk ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
    have h2k : 2 * k ∈ ({x 0, x 1} : Set ℕ) := hk.symm ▸ Set.mem_insert _ _
    have h2k1 : 2 * k + 1 ∈ ({x 0, x 1} : Set ℕ) :=
      hk.symm ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx0 hx1 h2k h2k1
    omega

/-- Pairwise adjacency characterization in `omegaEdgesStructure`. -/
theorem omegaEdgesStructure_relMap_pair_iff (a b : ℕ) :
    @Structure.RelMap Language.graph ℕ omegaEdgesStructure 2 Language.adj ![a, b] ↔
      ∃ k : ℕ, ({a, b} : Set ℕ) = {2 * k, 2 * k + 1} :=
  omegaEdgesStructure_relMap_iff_pair ![a, b]

/-- `omegaEdgesStructure` is a simple graph (irreflexive and symmetric). -/
theorem omegaEdgesStructure_models_simpleGraph :
    @Theory.Model Language.graph ℕ omegaEdgesStructure Language.Theory.simpleGraph := by
  let _ : Language.graph.Structure ℕ := omegaEdgesStructure
  rw [Language.Theory.simpleGraph_model_iff]
  exact ⟨⟨fun x h ↦ h.2 rfl⟩, ⟨fun x y h ↦ ⟨h.1.symm, h.2.symm⟩⟩⟩

/-- Point of `StructureSpace Language.graph ℕ` representing `omegaEdgesStructure`. -/
noncomputable def omegaEdgesSpace : StructureSpace Language.graph ℕ :=
  @StructureSpace.ofStructure Language.graph ℕ omegaEdgesStructure

/-- Unfolding identity for `omegaEdgesSpace`. -/
theorem omegaEdgesSpace_def :
    omegaEdgesSpace = @StructureSpace.ofStructure Language.graph ℕ omegaEdgesStructure := by
  rfl

/-- Decoding `omegaEdgesSpace` recovers `omegaEdgesStructure`. -/
@[simp] theorem omegaEdgesSpace_toStructure :
    omegaEdgesSpace.toStructure = omegaEdgesStructure :=
  StructureSpace.toStructure_ofStructure omegaEdgesStructure

/-- Relational evaluation on `omegaEdgesSpace`. -/
@[simp] theorem omegaEdgesSpace_relEval (x : Fin 2 → ℕ) :
    omegaEdgesSpace.relEval Language.adj x = decide (x 0 / 2 = x 1 / 2 ∧ x 0 ≠ x 1) := by
  classical
  let _ : Language.graph.Structure ℕ := omegaEdgesStructure
  rw [omegaEdgesSpace_def, StructureSpace.relEval_ofStructure]
  exact decide_eq_decide.mpr (omegaEdgesStructure_relMap x)

private def omegaEdgesBlockPerm (π : Equiv.Perm ℕ) :
    @Language.Equiv Language.graph ℕ ℕ omegaEdgesStructure omegaEdgesStructure :=
  @Language.Equiv.mk Language.graph ℕ ℕ omegaEdgesStructure omegaEdgesStructure
    { toFun := fun n ↦ 2 * π (n / 2) + n % 2
      invFun := fun n ↦ 2 * π.symm (n / 2) + n % 2
      left_inv := fun n ↦ by
        dsimp only
        have h1 : (2 * π (n / 2) + n % 2) / 2 = π (n / 2) := by omega
        have h2 : (2 * π (n / 2) + n % 2) % 2 = n % 2 := by omega
        rw [h1, h2, π.symm_apply_apply]; omega
      right_inv := fun n ↦ by
        dsimp only
        have h1 : (2 * π.symm (n / 2) + n % 2) / 2 = π.symm (n / 2) := by omega
        have h2 : (2 * π.symm (n / 2) + n % 2) % 2 = n % 2 := by omega
        rw [h1, h2, π.apply_symm_apply]; omega }
    (fun f ↦ Empty.elim f)
    (fun {m} R x ↦ by
      rcases m, R with ⟨_, ⟨⟩⟩
      simp only [omegaEdgesStructure_relMap, Function.comp_apply]
      have hdiv0 : (2 * π (x 0 / 2) + x 0 % 2) / 2 = π (x 0 / 2) := by omega
      have hdiv1 : (2 * π (x 1 / 2) + x 1 % 2) / 2 = π (x 1 / 2) := by omega
      rw [hdiv0, hdiv1, π.injective.eq_iff]
      refine and_congr_right fun hdiv ↦ ?_
      constructor
      · intro hne heq
        rw [heq] at hne
        exact hne rfl
      · intro hne heq
        rw [hdiv] at heq
        exact hne (by omega))

private lemma omegaEdges_fix_partner
    {g : @Language.Equiv Language.graph ℕ ℕ omegaEdgesStructure omegaEdgesStructure}
    {a b : ℕ} (ha : g a = a) (hdiv : a / 2 = b / 2) (hne : a ≠ b) : g b = b := by
  have hrel : @Structure.RelMap Language.graph ℕ omegaEdgesStructure 2 Language.adj ![a, b] :=
    ⟨hdiv, hne⟩
  have hrel' : @Structure.RelMap Language.graph ℕ omegaEdgesStructure 2
      Language.adj (g ∘ ![a, b]) :=
    (@Language.Equiv.map_rel Language.graph ℕ ℕ omegaEdgesStructure omegaEdgesStructure
      g 2 Language.adj ![a, b]).mpr hrel
  have h' := (omegaEdgesStructure_relMap (g ∘ ![a, b])).mp hrel'
  change g a / 2 = g b / 2 ∧ g a ≠ g b at h'
  rw [ha] at h'
  omega

/-- Any two distinct elements sharing a block `{2 * k, 2 * k + 1}` belong to each other's
singleton algebraic closure in `omegaEdgesStructure`. -/
theorem omegaEdges_partner_mem_autAcl {a b : ℕ} (hdiv : a / 2 = b / 2) (hne : a ≠ b) :
    b ∈ @autAcl Language.graph ℕ omegaEdgesStructure ({a} : Set ℕ) := by
  let _ : Language.graph.Structure ℕ := omegaEdgesStructure
  rw [mem_autAcl_iff]
  refine (Set.finite_singleton b).subset ?_
  rintro _ ⟨g, hg, rfl⟩
  have ha : g a = a := mem_autFixingSubgroup_iff.mp hg a rfl
  exact omegaEdges_fix_partner ha hdiv hne

/-- In `omegaEdgesStructure`, `2 * k + 1` is algebraic over `2 * k`. -/
theorem omegaEdges_odd_mem_autAcl_even (k : ℕ) :
    2 * k + 1 ∈ @autAcl Language.graph ℕ omegaEdgesStructure ({2 * k} : Set ℕ) :=
  omegaEdges_partner_mem_autAcl (by omega) (by omega)

/-- In `omegaEdgesStructure`, `2 * k` is algebraic over `2 * k + 1`. -/
theorem omegaEdges_even_mem_autAcl_odd (k : ℕ) :
    2 * k ∈ @autAcl Language.graph ℕ omegaEdgesStructure ({2 * k + 1} : Set ℕ) :=
  omegaEdges_partner_mem_autAcl (by omega) (by omega)

/-- In `omegaEdgesStructure`, `2 * k + 1` belongs to `tupleAutAcl Language.graph ![2 * k]`. -/
theorem omegaEdges_odd_mem_tupleAutAcl_even (k : ℕ) :
    2 * k + 1 ∈ @tupleAutAcl Language.graph ℕ omegaEdgesStructure 1 ![2 * k] := by
  let _ : Language.graph.Structure ℕ := omegaEdgesStructure
  rw [tupleAutAcl_def]
  have hr : Set.range (![2 * k] : Fin 1 → ℕ) = {2 * k} := by ext x; simp
  rw [hr]
  exact omegaEdges_odd_mem_autAcl_even k

private lemma omegaEdges_mem_tupleAutAcl_imp {n : ℕ} (a : Fin n → ℕ) {b : ℕ}
    (hb : b ∈ @tupleAutAcl Language.graph ℕ omegaEdgesStructure n a) :
    ∃ j : Fin n, b / 2 = a j / 2 := by
  classical
  let _ : Language.graph.Structure ℕ := omegaEdgesStructure
  by_contra hnone
  push Not at hnone
  rw [mem_tupleAutAcl_iff, mem_autAcl_iff] at hb
  let S : Finset ℕ := Finset.univ.image (fun j : Fin n ↦ a j / 2)
  let T : Set ℕ := (insert (b / 2) S : Finset ℕ)ᶜ
  have hTinf : T.Infinite := (insert (b / 2) S).finite_toSet.infinite_compl
  let f : T → autOrbit Language.graph (Set.range a) b := fun m ↦
    let g := omegaEdgesBlockPerm (Equiv.swap (b / 2) m.1)
    have hg : g ∈ autFixingSubgroup Language.graph (Set.range a) :=
      mem_autFixingSubgroup_iff.mpr fun x ⟨j, hj⟩ ↦ by
        subst hj
        have hne1 : a j / 2 ≠ b / 2 := (hnone j).symm
        have hne2 : a j / 2 ≠ m.1 := fun h ↦
          m.2 (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, h⟩)))
        change 2 * Equiv.swap (b / 2) m.1 (a j / 2) + a j % 2 = a j
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        omega
    ⟨g b, g, hg, rfl⟩
  have hf : Function.Injective f := fun m₁ m₂ h ↦ Subtype.ext <| by
    have hv := congrArg Subtype.val h
    change 2 * Equiv.swap (b / 2) m₁.1 (b / 2) + b % 2 =
      2 * Equiv.swap (b / 2) m₂.1 (b / 2) + b % 2 at hv
    simp only [Equiv.swap_apply_left] at hv
    omega
  exact false_of_infinite_injective hTinf.to_subtype hb f hf

/-- `omegaEdgesStructure` is highly algebraic. -/
theorem omegaEdges_isHighlyAlgebraic :
    @IsHighlyAlgebraic Language.graph ℕ omegaEdgesStructure := by
  let _ : Language.graph.Structure ℕ := omegaEdgesStructure
  rw [isHighlyAlgebraic_iff]
  intro F hF
  let k : ℕ := hF.toFinset.sup id + 1
  refine ⟨1, ![2 * k], fun hsub ↦ ?_⟩
  have hmem := hsub (omegaEdges_odd_mem_tupleAutAcl_even k)
  rcases hmem with hFmem | ⟨i, hi⟩
  · have hle := Finset.le_sup (f := id) (hF.mem_toFinset.mpr hFmem)
    dsimp only [id] at hle
    omega
  · simp only [Matrix.cons_val_fin_one] at hi
    omega

/-- `omegaEdgesSpace.toStructure` is highly algebraic. -/
theorem omegaEdgesSpace_isHighlyAlgebraic :
    @IsHighlyAlgebraic Language.graph ℕ omegaEdgesSpace.toStructure := by
  rw [omegaEdgesSpace_toStructure]
  exact omegaEdges_isHighlyAlgebraic

/-- `omegaEdgesStructure` realizes the mutual-algebraicity branch of the algebraic-closure
dichotomy for every finite parameter tuple `c`. -/
theorem omegaEdges_dichotomy_branch1 {m : ℕ} (c : Fin m → ℕ) :
    ∃ a b : ℕ, a ≠ b ∧ a ∉ Set.range c ∧ b ∉ Set.range c ∧
      b ∈ @autAcl Language.graph ℕ omegaEdgesStructure ({a} : Set ℕ) ∧
      a ∈ @autAcl Language.graph ℕ omegaEdgesStructure ({b} : Set ℕ) := by
  let k : ℕ := Finset.univ.sup c + 1
  have hc_lt : ∀ x ∈ Set.range c, x < 2 * k := fun x ⟨i, hi⟩ ↦ by
    have hle := Finset.le_sup (f := c) (Finset.mem_univ i)
    omega
  refine ⟨2 * k, 2 * k + 1, by omega, fun h ↦ by have := hc_lt _ h; omega,
    fun h ↦ by have := hc_lt _ h; omega, omegaEdges_odd_mem_autAcl_even k,
    omegaEdges_even_mem_autAcl_odd k⟩

/-- The disjoint-copies branch of the algebraic-closure dichotomy fails for `omegaEdgesStructure`
for every finite parameter tuple `c`. -/
theorem omegaEdges_not_dichotomy_branch2 {m : ℕ} (c : Fin m → ℕ) :
    ¬ ∃ (n : ℕ) (a : Fin n → ℕ) (b : ℕ),
      Disjoint (Set.range a) ({b} : Set ℕ) ∧
      Disjoint (Set.range a) (Set.range c) ∧
      b ∉ Set.range c ∧
      b ∈ @tupleAutAcl Language.graph ℕ omegaEdgesStructure n a ∧
      ∃ aSeq : ℕ → (Fin n → ℕ),
        Pairwise (fun i j ↦ Disjoint (Set.range (aSeq i)) (Set.range (aSeq j))) ∧
        ∀ i : ℕ, @SameQFType Language.graph ℕ omegaEdgesStructure (n + 1)
          (Fin.snoc (aSeq i) b) (Fin.snoc a b) := by
  let _ : Language.graph.Structure ℕ := omegaEdgesStructure
  rintro ⟨n, a, b, hab, -, -, hbacl, aSeq, hpair, hqft⟩
  obtain ⟨j, hdiv⟩ := omegaEdges_mem_tupleAutAcl_imp a hbacl
  have hne : a j ≠ b := fun h ↦ Set.disjoint_singleton_right.mp hab ⟨j, h⟩
  let ts : Fin 2 → Language.graph.Term (Fin (n + 1) ⊕ Fin 0) :=
    ![Term.var (Sum.inl j.castSucc), Term.var (Sum.inl (Fin.last n))]
  let φ : Language.graph.Formula (Fin (n + 1)) := Language.adj.boundedFormula ts
  have hφ : φ.IsQF := (BoundedFormula.IsAtomic.rel _ _).isQF
  have hreal_iff (u : Fin n → ℕ) :
      φ.Realize (Fin.snoc u b) ↔ Structure.RelMap Language.adj ![u j, b] := by
    simp only [φ, Formula.Realize, BoundedFormula.realize_rel]
    refine iff_of_eq (congrArg (Structure.RelMap Language.adj) ?_)
    ext k; fin_cases k <;> simp [ts]
  have ha_real : φ.Realize (Fin.snoc a b) := (hreal_iff a).mpr ⟨hdiv.symm, hne⟩
  have hseq (i : ℕ) : aSeq i j / 2 = b / 2 ∧ aSeq i j ≠ b :=
    (omegaEdgesStructure_relMap ![aSeq i j, b]).mp
      ((hreal_iff (aSeq i)).mp ((hqft i φ hφ).mpr ha_real))
  have h01 : aSeq 0 j = aSeq 1 j := by
    have h0 := hseq 0
    have h1 := hseq 1
    omega
  exact Set.disjoint_left.mp (hpair (by decide : (0 : ℕ) ≠ 1)) ⟨j, rfl⟩ ⟨j, h01.symm⟩

/-- `omegaEdgesStructure` is not countably quasi-random. -/
theorem omegaEdges_not_isCountablyQuasiRandom :
    ¬ @IsCountablyQuasiRandom Language.graph ℕ omegaEdgesStructure := by
  let _ : Language.graph.Structure ℕ := omegaEdgesStructure
  have _ : ∀ n, Countable (Language.graph.Relations n) := countable_graph_relations
  intro hqr
  exact not_isHighlyAlgebraic_of_isCountablyQuasiRandom hqr omegaEdges_isHighlyAlgebraic

/-- `omegaEdgesSpace` is not quasi-random. -/
theorem omegaEdgesSpace_not_isQuasiRandom : ¬ IsQuasiRandom omegaEdgesSpace := by
  have _ : ∀ n, Countable (Language.graph.Relations n) := countable_graph_relations
  intro hqr
  exact not_isHighlyAlgebraic_of_isQuasiRandom hqr omegaEdgesSpace_isHighlyAlgebraic

end OmegaEdges

/-! ### Countably Many Disjoint Infinite Stars -/

section OmegaStars

/-- Graph structure on `ℕ × ℕ` comprising countably many disjoint infinite stars: two pairs
`(n₀, n₁)` and `(m₀, m₁)` are adjacent iff `n₀ = m₀` and either `n₁ = 0 < m₁` or `m₁ = 0 < n₁`. -/
@[instance_reducible]
def omegaStarsStructure : Language.graph.Structure (ℕ × ℕ) where
  funMap f := Empty.elim f
  RelMap
    | .adj, x =>
      (x 0).1 = (x 1).1 ∧
        (((x 0).2 = 0 ∧ 0 < (x 1).2) ∨ ((x 1).2 = 0 ∧ 0 < (x 0).2))

/-- Function interpretation of `omegaStarsStructure` eliminates empty function symbols. -/
theorem omegaStarsStructure_funMap {n : ℕ} (f : Language.graph.Functions n)
    (x : Fin n → ℕ × ℕ) :
    @Structure.funMap Language.graph (ℕ × ℕ) omegaStarsStructure n f x = Empty.elim f :=
  Empty.elim f

/-- Adjacency characterization in `omegaStarsStructure`. -/
@[simp] theorem omegaStarsStructure_relMap (x : Fin 2 → ℕ × ℕ) :
    @Structure.RelMap Language.graph (ℕ × ℕ) omegaStarsStructure 2 Language.adj x ↔
      (x 0).1 = (x 1).1 ∧
        (((x 0).2 = 0 ∧ 0 < (x 1).2) ∨ ((x 1).2 = 0 ∧ 0 < (x 0).2)) := by
  rfl

/-- `omegaStarsStructure` is a simple graph (irreflexive and symmetric). -/
theorem omegaStarsStructure_models_simpleGraph :
    @Theory.Model Language.graph (ℕ × ℕ) omegaStarsStructure Language.Theory.simpleGraph := by
  let _ : Language.graph.Structure (ℕ × ℕ) := omegaStarsStructure
  rw [Language.Theory.simpleGraph_model_iff]
  refine ⟨⟨fun x h ↦ ?_⟩, ⟨fun x y h ↦ ?_⟩⟩
  · rcases (omegaStarsStructure_relMap ![x, x]).mp h with ⟨_, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩ <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1 <;>
      omega
  · exact ⟨h.1.symm, h.2.symm⟩

/-- Point of `StructureSpace Language.graph (ℕ × ℕ)` representing `omegaStarsStructure`. -/
noncomputable def omegaStarsSpace : StructureSpace Language.graph (ℕ × ℕ) :=
  @StructureSpace.ofStructure Language.graph (ℕ × ℕ) omegaStarsStructure

/-- Unfolding identity for `omegaStarsSpace`. -/
theorem omegaStarsSpace_def :
    omegaStarsSpace = @StructureSpace.ofStructure Language.graph (ℕ × ℕ) omegaStarsStructure := by
  rfl

/-- Decoding `omegaStarsSpace` recovers `omegaStarsStructure`. -/
@[simp] theorem omegaStarsSpace_toStructure :
    omegaStarsSpace.toStructure = omegaStarsStructure :=
  StructureSpace.toStructure_ofStructure omegaStarsStructure

/-- Relational evaluation on `omegaStarsSpace`. -/
@[simp] theorem omegaStarsSpace_relEval (x : Fin 2 → ℕ × ℕ) :
    omegaStarsSpace.relEval Language.adj x =
      decide ((x 0).1 = (x 1).1 ∧
        (((x 0).2 = 0 ∧ 0 < (x 1).2) ∨ ((x 1).2 = 0 ∧ 0 < (x 0).2))) := by
  classical
  let _ : Language.graph.Structure (ℕ × ℕ) := omegaStarsStructure
  rw [omegaStarsSpace_def, StructureSpace.relEval_ofStructure]
  exact decide_eq_decide.mpr (omegaStarsStructure_relMap x)

/-- Transport of `omegaStarsSpace` to the carrier `ℕ` along a pairing bijection `ℕ × ℕ ≃ ℕ`. -/
noncomputable def omegaStarsNatSpace : StructureSpace Language.graph ℕ :=
  omegaStarsSpace.mapEquiv Nat.pairEquiv

/-- `omegaStarsNatSpace.toStructure` is isomorphic to `omegaStarsStructure`. -/
theorem omegaStarsNatSpace_iso :
    Nonempty (@Language.Equiv Language.graph (ℕ × ℕ) ℕ
      omegaStarsStructure omegaStarsNatSpace.toStructure) := by
  let _ : Language.graph.Structure (ℕ × ℕ) := omegaStarsStructure
  have hS : omegaStarsNatSpace.toStructure =
      @Equiv.inducedStructure Language.graph (ℕ × ℕ) ℕ omegaStarsStructure Nat.pairEquiv := by
    rw [omegaStarsNatSpace, StructureSpace.toStructure_mapEquiv, omegaStarsSpace_toStructure]
  rw [hS]
  exact ⟨@Equiv.inducedStructureEquiv Language.graph (ℕ × ℕ) ℕ omegaStarsStructure Nat.pairEquiv⟩

private def omegaStarsIndexPerm (π : Equiv.Perm ℕ) :
    @Language.Equiv Language.graph (ℕ × ℕ) (ℕ × ℕ) omegaStarsStructure omegaStarsStructure :=
  @Language.Equiv.mk Language.graph (ℕ × ℕ) (ℕ × ℕ) omegaStarsStructure omegaStarsStructure
    (Equiv.prodCongr π (_root_.Equiv.refl ℕ))
    (fun f ↦ Empty.elim f)
    (fun {m} R x ↦ by
      rcases m, R with ⟨_, ⟨⟩⟩
      simp only [omegaStarsStructure_relMap, Equiv.toFun_as_coe, Function.comp_apply,
        Equiv.prodCongr_apply, Equiv.coe_refl]
      dsimp only [Prod.map, id_eq]
      rw [π.injective.eq_iff])

private def omegaStarsLeafSwap (k i₁ i₂ : ℕ) (hi₁ : 0 < i₁) (hi₂ : 0 < i₂) :
    @Language.Equiv Language.graph (ℕ × ℕ) (ℕ × ℕ) omegaStarsStructure omegaStarsStructure :=
  @Language.Equiv.mk Language.graph (ℕ × ℕ) (ℕ × ℕ) omegaStarsStructure omegaStarsStructure
    (Equiv.swap (k, i₁) (k, i₂))
    (fun f ↦ Empty.elim f)
    (fun {m} R x ↦ by
      rcases m, R with ⟨_, ⟨⟩⟩
      have hfst (p : ℕ × ℕ) : (Equiv.swap (k, i₁) (k, i₂) p).1 = p.1 := by
        by_cases h1 : p = (k, i₁)
        · subst h1; simp
        · by_cases h2 : p = (k, i₂)
          · subst h2; simp
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      have hsnd0 (p : ℕ × ℕ) : (Equiv.swap (k, i₁) (k, i₂) p).2 = 0 ↔ p.2 = 0 := by
        by_cases h1 : p = (k, i₁)
        · subst h1; simp only [Equiv.swap_apply_left]; omega
        · by_cases h2 : p = (k, i₂)
          · subst h2; simp only [Equiv.swap_apply_right]; omega
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      have hsndpos (p : ℕ × ℕ) : 0 < (Equiv.swap (k, i₁) (k, i₂) p).2 ↔ 0 < p.2 := by
        have := hsnd0 p; omega
      simp only [omegaStarsStructure_relMap, Equiv.toFun_as_coe, Function.comp_apply,
        hfst, hsnd0, hsndpos])

private lemma omegaStars_fix_center
    {g : @Language.Equiv Language.graph (ℕ × ℕ) (ℕ × ℕ) omegaStarsStructure omegaStarsStructure}
    {k i : ℕ} (hi : 0 < i) (hfix : g (k, i) = (k, i)) : g (k, 0) = (k, 0) := by
  have hrel : @Structure.RelMap Language.graph (ℕ × ℕ) omegaStarsStructure
      2 Language.adj ![(k, i), (k, 0)] :=
    ⟨rfl, Or.inr ⟨rfl, hi⟩⟩
  have hrel' : @Structure.RelMap Language.graph (ℕ × ℕ) omegaStarsStructure
      2 Language.adj (g ∘ ![(k, i), (k, 0)]) :=
    (@Language.Equiv.map_rel Language.graph (ℕ × ℕ) (ℕ × ℕ) omegaStarsStructure
      omegaStarsStructure g 2 Language.adj ![(k, i), (k, 0)]).mpr hrel
  have h' := (omegaStarsStructure_relMap (g ∘ ![(k, i), (k, 0)])).mp hrel'
  change (g (k, i)).1 = (g (k, 0)).1 ∧
    (((g (k, i)).2 = 0 ∧ 0 < (g (k, 0)).2) ∨ ((g (k, 0)).2 = 0 ∧ 0 < (g (k, i)).2)) at h'
  rw [hfix] at h'
  rcases h' with ⟨hfst, ⟨h0, _⟩ | ⟨h0, _⟩⟩
  · omega
  · exact Prod.ext hfst.symm h0

/-- In `omegaStarsStructure`, the star center `(k, 0)` belongs to the algebraic closure of any
leaf `(k, i)` with `0 < i`. -/
theorem omegaStars_center_mem_tupleAutAcl_leaf {k i : ℕ} (hi : 0 < i) :
    (k, 0) ∈ @tupleAutAcl Language.graph (ℕ × ℕ) omegaStarsStructure 1 ![(k, i)] := by
  let _ : Language.graph.Structure (ℕ × ℕ) := omegaStarsStructure
  rw [mem_tupleAutAcl_iff, mem_autAcl_iff]
  refine (Set.finite_singleton (k, 0)).subset ?_
  rintro _ ⟨g, hg, rfl⟩
  have hfix : g (k, i) = (k, i) := mem_autFixingSubgroup_iff.mp hg (k, i) ⟨0, rfl⟩
  exact omegaStars_fix_center hi hfix

/-- Elements in distinct stars have infinite orbit when fixing `{a}` in `omegaStarsStructure`. -/
theorem omegaStars_not_mem_autAcl_of_fst_ne {a b : ℕ × ℕ} (hne : a.1 ≠ b.1) :
    b ∉ @autAcl Language.graph (ℕ × ℕ) omegaStarsStructure ({a} : Set (ℕ × ℕ)) := by
  let _ : Language.graph.Structure (ℕ × ℕ) := omegaStarsStructure
  rw [mem_autAcl_iff]
  intro hfin
  let T : Set ℕ := ({a.1} : Set ℕ)ᶜ
  have hTinf : T.Infinite := (Set.finite_singleton a.1).infinite_compl
  let f : T → autOrbit Language.graph ({a} : Set (ℕ × ℕ)) b :=
    fun m ↦
      let g := omegaStarsIndexPerm (Equiv.swap b.1 m.1)
      have hg : g ∈ autFixingSubgroup Language.graph ({a} : Set (ℕ × ℕ)) :=
        mem_autFixingSubgroup_iff.mpr fun x hx ↦ by
          rw [Set.mem_singleton_iff.mp hx]
          refine Prod.ext ?_ rfl
          change Equiv.swap b.1 m.1 a.1 = a.1
          exact Equiv.swap_apply_of_ne_of_ne hne
            (fun h ↦ m.2 (Set.mem_singleton_iff.mpr h.symm))
      ⟨g b, g, hg, rfl⟩
  have hf : Function.Injective f := fun m₁ m₂ h ↦ Subtype.ext <| by
    have hv := congrArg Prod.fst (congrArg Subtype.val h)
    change Equiv.swap b.1 m₁.1 b.1 = Equiv.swap b.1 m₂.1 b.1 at hv
    simpa only [Equiv.swap_apply_left] using hv
  exact false_of_infinite_injective hTinf.to_subtype hfin f hf

/-- Every leaf `b` with `0 < b.2` lies outside `autAcl {a}` for every `a ≠ b` in
`omegaStarsStructure`. -/
theorem omegaStars_not_mem_autAcl_of_snd_pos {a b : ℕ × ℕ} (hne : a ≠ b) (hb : 0 < b.2) :
    b ∉ @autAcl Language.graph (ℕ × ℕ) omegaStarsStructure ({a} : Set (ℕ × ℕ)) := by
  by_cases hfst : a.1 ≠ b.1
  · exact omegaStars_not_mem_autAcl_of_fst_ne hfst
  · push Not at hfst
    let _ : Language.graph.Structure (ℕ × ℕ) := omegaStarsStructure
    rw [mem_autAcl_iff]
    intro hfin
    let T : Set ℕ := ({0, a.2} : Finset ℕ)ᶜ
    have hTinf : T.Infinite := ({0, a.2} : Finset ℕ).finite_toSet.infinite_compl
    let f : T → autOrbit Language.graph ({a} : Set (ℕ × ℕ)) b :=
      fun j ↦
        have hj0 : 0 < j.1 := Nat.pos_of_ne_zero fun h ↦ j.2 (by simp [h])
        have hja : j.1 ≠ a.2 := fun h ↦ j.2 (by simp [h])
        let g := omegaStarsLeafSwap b.1 b.2 j.1 hb hj0
        have hg : g ∈ autFixingSubgroup Language.graph ({a} : Set (ℕ × ℕ)) :=
          mem_autFixingSubgroup_iff.mpr fun x hx ↦ by
            rw [Set.mem_singleton_iff.mp hx]
            have hne1 : a ≠ (b.1, b.2) := by rwa [Prod.eta]
            have hne2 : a ≠ (b.1, j.1) := fun h ↦ hja (congrArg Prod.snd h).symm
            exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
        ⟨g b, g, hg, rfl⟩
    have hf : Function.Injective f := fun j₁ j₂ h ↦ Subtype.ext <| by
      have hv := congrArg Prod.snd (congrArg Subtype.val h)
      have hb1 : b = (b.1, b.2) := (Prod.eta b).symm
      change (Equiv.swap (b.1, b.2) (b.1, j₁.1) b).2 =
        (Equiv.swap (b.1, b.2) (b.1, j₂.1) b).2 at hv
      rw [hb1, Equiv.swap_apply_left, Equiv.swap_apply_left] at hv
      exact hv
    exact false_of_infinite_injective hTinf.to_subtype hfin f hf

/-- `omegaStarsStructure` is highly algebraic. -/
theorem omegaStars_isHighlyAlgebraic :
    @IsHighlyAlgebraic Language.graph (ℕ × ℕ) omegaStarsStructure := by
  let _ : Language.graph.Structure (ℕ × ℕ) := omegaStarsStructure
  rw [isHighlyAlgebraic_iff]
  intro F hF
  let k : ℕ := hF.toFinset.sup Prod.fst + 1
  refine ⟨1, ![(k, 1)], fun hsub ↦ ?_⟩
  have hmem := hsub (omegaStars_center_mem_tupleAutAcl_leaf Nat.one_pos (k := k))
  rcases hmem with hFmem | ⟨i, hi⟩
  · have hle := Finset.le_sup (f := Prod.fst) (hF.mem_toFinset.mpr hFmem)
    dsimp only at hle
    omega
  · simp only [Matrix.cons_val_fin_one, Prod.mk.injEq] at hi
    omega

/-- The mutual-algebraicity branch of the algebraic-closure dichotomy fails in
`omegaStarsStructure` for every finite parameter tuple `c`: no two distinct elements are mutually
algebraic. -/
theorem omegaStars_not_dichotomy_branch1 {m : ℕ} (c : Fin m → ℕ × ℕ) :
    ¬ ∃ a b : ℕ × ℕ, a ≠ b ∧ a ∉ Set.range c ∧ b ∉ Set.range c ∧
      b ∈ @autAcl Language.graph (ℕ × ℕ) omegaStarsStructure ({a} : Set (ℕ × ℕ)) ∧
      a ∈ @autAcl Language.graph (ℕ × ℕ) omegaStarsStructure ({b} : Set (ℕ × ℕ)) := by
  rintro ⟨a, b, hne, -, -, hb, ha⟩
  by_cases hfst : a.1 ≠ b.1
  · exact omegaStars_not_mem_autAcl_of_fst_ne hfst hb
  · push Not at hfst
    rcases Nat.eq_zero_or_pos b.2 with hb0 | hbpos
    · have hapos : 0 < a.2 := Nat.pos_of_ne_zero fun ha0 ↦
        hne (Prod.ext hfst (ha0.trans hb0.symm))
      exact omegaStars_not_mem_autAcl_of_snd_pos hne.symm hapos ha
    · exact omegaStars_not_mem_autAcl_of_snd_pos hne hbpos hb

private lemma omegaStars_dichotomy_branch2_aut {m : ℕ} (c : Fin m → ℕ × ℕ) :
    ∃ (n : ℕ) (a : Fin n → ℕ × ℕ) (b : ℕ × ℕ),
      Disjoint (Set.range a) ({b} : Set (ℕ × ℕ)) ∧
      Disjoint (Set.range a) (Set.range c) ∧
      b ∉ Set.range c ∧
      b ∈ @tupleAutAcl Language.graph (ℕ × ℕ) omegaStarsStructure n a ∧
      ∃ aSeq : ℕ → (Fin n → ℕ × ℕ),
        Pairwise (fun i j ↦ Disjoint (Set.range (aSeq i)) (Set.range (aSeq j))) ∧
        ∀ i : ℕ, ∃ g : @Language.Equiv Language.graph (ℕ × ℕ) (ℕ × ℕ)
          omegaStarsStructure omegaStarsStructure,
          (g : ℕ × ℕ → ℕ × ℕ) ∘ Fin.snoc a b = Fin.snoc (aSeq i) b := by
  let k : ℕ := Finset.univ.sup (fun i ↦ (c i).1) + 1
  have hck (p : ℕ × ℕ) (hp : p ∈ Set.range c) : p.1 < k := by
    obtain ⟨i, rfl⟩ := hp
    have hle := Finset.le_sup (f := fun i ↦ (c i).1) (Finset.mem_univ i)
    omega
  refine ⟨1, ![(k, 1)], (k, 0), ?_, ?_, ?_,
    omegaStars_center_mem_tupleAutAcl_leaf Nat.one_pos, fun i ↦ ![(k, i + 1)], ?_, fun i ↦ ?_⟩
  · exact Set.disjoint_singleton_right.mpr (by simp)
  · exact Set.disjoint_left.mpr fun p hp1 hp2 ↦ by
      rcases hp1 with ⟨j, rfl⟩
      exact absurd (hck _ hp2) (by simp)
  · exact fun hp ↦ absurd (hck _ hp) (by simp)
  · intro i j hij
    exact Set.disjoint_left.mpr fun p ⟨r, hr⟩ ⟨s, hs⟩ ↦ by
      simp only [Matrix.cons_val_fin_one] at hr hs
      have hEq := congrArg Prod.snd (hr.trans hs.symm)
      omega
  · refine ⟨omegaStarsLeafSwap k 1 (i + 1) Nat.one_pos (Nat.succ_pos i), ?_⟩
    funext r
    refine Fin.lastCases ?_ (fun j ↦ ?_) r
    · simp only [Function.comp_apply, Fin.snoc_last]
      exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
    · simp only [Function.comp_apply, Fin.snoc_castSucc, Fin.eq_zero j, Matrix.cons_val_zero]
      exact Equiv.swap_apply_left (k, 1) (k, i + 1)

/-- `omegaStarsStructure` directly realizes the disjoint-copies branch of the algebraic-closure
dichotomy for every finite parameter tuple `c`. -/
theorem omegaStars_dichotomy_branch2 {m : ℕ} (c : Fin m → ℕ × ℕ) :
    ∃ (n : ℕ) (a : Fin n → ℕ × ℕ) (b : ℕ × ℕ),
      Disjoint (Set.range a) ({b} : Set (ℕ × ℕ)) ∧
      Disjoint (Set.range a) (Set.range c) ∧
      b ∉ Set.range c ∧
      b ∈ @tupleAutAcl Language.graph (ℕ × ℕ) omegaStarsStructure n a ∧
      ∃ aSeq : ℕ → (Fin n → ℕ × ℕ),
        Pairwise (fun i j ↦ Disjoint (Set.range (aSeq i)) (Set.range (aSeq j))) ∧
        ∀ i : ℕ, @SameQFType Language.graph (ℕ × ℕ) omegaStarsStructure (n + 1)
          (Fin.snoc (aSeq i) b) (Fin.snoc a b) := by
  let _ : Language.graph.Structure (ℕ × ℕ) := omegaStarsStructure
  obtain ⟨n, a, b, hab, hac, hbnot, hbacl, aSeq, hpair, haut⟩ :=
    omegaStars_dichotomy_branch2_aut c
  refine ⟨n, a, b, hab, hac, hbnot, hbacl, aSeq, hpair, fun i ↦ ?_⟩
  obtain ⟨g, hg⟩ := haut i
  exact hg ▸ PaperLib.FirstOrder.Language.Equiv.sameQFType_comp_self g (Fin.snoc a b)

/-- The canonical orbit-completion expansion of `omegaStarsStructure` is `R`-ultrahomogeneous. -/
theorem omegaStars_orbitExpanded_isRUltrahomogeneous :
    @IsRUltrahomogeneous (@orbitLanguage Language.graph (ℕ × ℕ) omegaStarsStructure)
      (OrbitExpanded Language.graph (ℕ × ℕ))
      (@instStructureOrbitExpanded Language.graph (ℕ × ℕ) omegaStarsStructure) :=
  @isRUltrahomogeneous_orbitExpanded Language.graph (ℕ × ℕ) omegaStarsStructure

/-- The orbit-completion expansion `OrbitExpanded Language.graph (ℕ × ℕ)` of
`omegaStarsStructure` is highly algebraic. -/
theorem omegaStars_orbitExpanded_isHighlyAlgebraic :
    @IsHighlyAlgebraic (@orbitLanguage Language.graph (ℕ × ℕ) omegaStarsStructure)
      (OrbitExpanded Language.graph (ℕ × ℕ))
      (@instStructureOrbitExpanded Language.graph (ℕ × ℕ) omegaStarsStructure) := by
  let _ : Language.graph.Structure (ℕ × ℕ) := omegaStarsStructure
  let S' := @instStructureOrbitExpanded Language.graph (ℕ × ℕ) omegaStarsStructure
  exact (isHighlyAlgebraic_iff_of_aut_eq S' omegaStarsStructure fun σ ↦
    (@aut_eq_orbitExpanded Language.graph (ℕ × ℕ) omegaStarsStructure σ).symm).mpr
      omegaStars_isHighlyAlgebraic

/-- The mutual-algebraicity branch of the algebraic-closure dichotomy also fails on the
orbit-completion expansion `OrbitExpanded Language.graph (ℕ × ℕ)` of `omegaStarsStructure`. -/
theorem omegaStars_orbitExpanded_not_dichotomy_branch1 {m : ℕ}
    (c : Fin m → OrbitExpanded Language.graph (ℕ × ℕ)) :
    ¬ ∃ a b : OrbitExpanded Language.graph (ℕ × ℕ), a ≠ b ∧ a ∉ Set.range c ∧ b ∉ Set.range c ∧
      b ∈ @autAcl (@orbitLanguage Language.graph (ℕ × ℕ) omegaStarsStructure)
        (OrbitExpanded Language.graph (ℕ × ℕ))
        (@instStructureOrbitExpanded Language.graph (ℕ × ℕ) omegaStarsStructure) ({a} : Set _) ∧
      a ∈ @autAcl (@orbitLanguage Language.graph (ℕ × ℕ) omegaStarsStructure)
        (OrbitExpanded Language.graph (ℕ × ℕ))
        (@instStructureOrbitExpanded Language.graph (ℕ × ℕ) omegaStarsStructure)
        ({b} : Set _) := by
  let _ : Language.graph.Structure (ℕ × ℕ) := omegaStarsStructure
  rw [show (@autAcl (@orbitLanguage Language.graph (ℕ × ℕ) omegaStarsStructure)
      (OrbitExpanded Language.graph (ℕ × ℕ))
      (@instStructureOrbitExpanded Language.graph (ℕ × ℕ) omegaStarsStructure)) =
      (@autAcl Language.graph (ℕ × ℕ) omegaStarsStructure) from
    funext fun A ↦ @autAcl_orbitExpanded Language.graph (ℕ × ℕ) omegaStarsStructure A]
  exact omegaStars_not_dichotomy_branch1 c

/-- The `R`-ultrahomogeneous orbit-completion expansion `OrbitExpanded Language.graph (ℕ × ℕ)` of
`omegaStarsStructure` realizes the disjoint-copies branch of the algebraic-closure dichotomy for
every finite parameter tuple `c`. -/
theorem omegaStars_orbitExpanded_dichotomy_branch2 {m : ℕ}
    (c : Fin m → OrbitExpanded Language.graph (ℕ × ℕ)) :
    ∃ (n : ℕ) (a : Fin n → OrbitExpanded Language.graph (ℕ × ℕ))
      (b : OrbitExpanded Language.graph (ℕ × ℕ)),
      Disjoint (Set.range a) ({b} : Set (OrbitExpanded Language.graph (ℕ × ℕ))) ∧
      Disjoint (Set.range a) (Set.range c) ∧
      b ∉ Set.range c ∧
      b ∈ @tupleAutAcl (@orbitLanguage Language.graph (ℕ × ℕ) omegaStarsStructure)
        (OrbitExpanded Language.graph (ℕ × ℕ))
        (@instStructureOrbitExpanded Language.graph (ℕ × ℕ) omegaStarsStructure) n a ∧
      ∃ aSeq : ℕ → (Fin n → OrbitExpanded Language.graph (ℕ × ℕ)),
        Pairwise (fun i j ↦ Disjoint (Set.range (aSeq i)) (Set.range (aSeq j))) ∧
        ∀ i : ℕ, @SameQFType (@orbitLanguage Language.graph (ℕ × ℕ) omegaStarsStructure)
          (OrbitExpanded Language.graph (ℕ × ℕ))
          (@instStructureOrbitExpanded Language.graph (ℕ × ℕ) omegaStarsStructure)
          (n + 1) (Fin.snoc (aSeq i) b) (Fin.snoc a b) := by
  let _ : Language.graph.Structure (ℕ × ℕ) := omegaStarsStructure
  let _ : (@orbitLanguage Language.graph (ℕ × ℕ) omegaStarsStructure).Structure
      (OrbitExpanded Language.graph (ℕ × ℕ)) :=
    @instStructureOrbitExpanded Language.graph (ℕ × ℕ) omegaStarsStructure
  obtain ⟨n, a, b, hab, hac, hbnot, hbacl, aSeq, hpair, haut⟩ :=
    omegaStars_dichotomy_branch2_aut (c : Fin m → ℕ × ℕ)
  refine ⟨n, a, b, hab, hac, hbnot, ?_, aSeq, hpair, fun i ↦ ?_⟩
  · rwa [@tupleAutAcl_orbitExpanded Language.graph (ℕ × ℕ) omegaStarsStructure n a]
  · obtain ⟨g, hg⟩ := haut i
    let g' := @autEquivOrbitExpanded Language.graph (ℕ × ℕ) omegaStarsStructure g
    have hg' : (g' : OrbitExpanded Language.graph (ℕ × ℕ) →
        OrbitExpanded Language.graph (ℕ × ℕ)) ∘ Fin.snoc a b = Fin.snoc (aSeq i) b := hg
    exact hg' ▸ PaperLib.FirstOrder.Language.Equiv.sameQFType_comp_self g' (Fin.snoc a b)

/-- `omegaStarsStructure` is not countably quasi-random. -/
theorem omegaStars_not_isCountablyQuasiRandom :
    ¬ @IsCountablyQuasiRandom Language.graph (ℕ × ℕ) omegaStarsStructure := by
  let _ : Language.graph.Structure (ℕ × ℕ) := omegaStarsStructure
  have _ : ∀ n, Countable (Language.graph.Relations n) := countable_graph_relations
  intro hqr
  exact not_isHighlyAlgebraic_of_isCountablyQuasiRandom hqr omegaStars_isHighlyAlgebraic

/-- `omegaStarsNatSpace.toStructure` is highly algebraic. -/
theorem omegaStarsNatSpace_isHighlyAlgebraic :
    @IsHighlyAlgebraic Language.graph ℕ omegaStarsNatSpace.toStructure := by
  let _ : Language.graph.Structure (ℕ × ℕ) := omegaStarsStructure
  have hS : omegaStarsNatSpace.toStructure =
      @Equiv.inducedStructure Language.graph (ℕ × ℕ) ℕ omegaStarsStructure Nat.pairEquiv := by
    rw [omegaStarsNatSpace, StructureSpace.toStructure_mapEquiv, omegaStarsSpace_toStructure]
  rw [hS]
  let _ : Language.graph.Structure ℕ :=
    @Equiv.inducedStructure Language.graph (ℕ × ℕ) ℕ omegaStarsStructure Nat.pairEquiv
  exact (isHighlyAlgebraic_iff_of_equiv
    (@Equiv.inducedStructureEquiv Language.graph (ℕ × ℕ) ℕ omegaStarsStructure
      Nat.pairEquiv)).mp omegaStars_isHighlyAlgebraic

/-- `omegaStarsNatSpace` is not quasi-random. -/
theorem omegaStarsNatSpace_not_isQuasiRandom : ¬ IsQuasiRandom omegaStarsNatSpace := by
  have _ : ∀ n, Countable (Language.graph.Relations n) := countable_graph_relations
  intro hqr
  exact not_isHighlyAlgebraic_of_isQuasiRandom hqr omegaStarsNatSpace_isHighlyAlgebraic

/-- `omegaStarsNatSpace.toStructure` is not countably quasi-random. -/
theorem omegaStarsNatSpace_not_isCountablyQuasiRandom :
    ¬ @IsCountablyQuasiRandom Language.graph ℕ omegaStarsNatSpace.toStructure := by
  rw [isCountablyQuasiRandom_toStructure_iff]
  exact omegaStarsNatSpace_not_isQuasiRandom

end OmegaStars

end Papers.arxiv_2408_07454
