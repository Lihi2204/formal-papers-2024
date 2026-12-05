module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Keller, Anna Muranova, "Recurrence
   and transience for non-Archimedean and directed graphs", arXiv:2406.17344,
   https://arxiv.org/abs/2406.17344, DOI: https://doi.org/10.1002/mana.70040. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17344.GraphOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Graph Laplacians, Dirichlet Energy Forms, Green's Formula, and Exhaustions

This module formalizes the normalized graph Laplacian, restricted Laplacian, symmetric energy
bilinear form, quadratic energy form, Green's formula, functional inequalities, path resistance
bounds, and connected exhaustions for locally finite weighted graphs over ordered fields:

1. **Graph Laplacians and energy forms**:
   `graphLaplacian`, `restrictLaplacian`, `energyBilin`, `energyForm`, linearity, and finite-support
   integrability on locally finite graphs.
2. **Green's formula, divergence theorem, and functional inequalities**:
   `finsum_vertexWeight_mul_graphLaplacian`, `finsum_vertexWeight_mul_graphLaplacian_comm`,
   `finsum_graphLaplacian_mul_vertexWeight_eq_zero`, `energyForm_eq_zero_iff`, Cauchy–Schwarz
   (`energyBilin_sq_le`), Young's inequality (`abs_energyBilin_le_young`,
   `energyForm_sub_le_young`), Markov contraction (`energyForm_le_of_abs_sub_le`,
   `energyForm_max_zero_le`), single-edge bounds (`mul_sq_sub_le_energyForm`,
   `sq_sub_le_inv_mul_energyForm`), and path resistance bounds (`exists_path_resistance_bound`).
3. **Connected graph exhaustions**:
   `IsExhaustion` and `exists_isExhaustion` on countable nonempty connected locally finite graphs.

## Main declarations

- `graphLaplacian`, `restrictLaplacian`, `energyBilin`, `energyForm`,
  `graphLaplacian_eq_sub_transOp`, `restrictLaplacian_eq_sub_restrictTransOp`
- `finsum_vertexWeight_mul_graphLaplacian`, `finsum_vertexWeight_mul_graphLaplacian_comm`,
  `finsum_graphLaplacian_mul_vertexWeight_eq_zero`, `energyForm_eq_zero_iff`
- `energyBilin_sq_le`, `abs_energyBilin_le_young`, `energyForm_sub_le_young`,
  `energyForm_le_of_abs_sub_le`, `energyForm_max_zero_le`
- `mul_sq_sub_le_energyForm`, `sq_sub_le_inv_mul_energyForm`, `exists_path_resistance_bound`
- `IsExhaustion`, `exists_isExhaustion`

## Source correspondence

- `main.tex` (`arXiv:2406.17344`, Section 2.1, lines 208–221,
  246–257, and 308):
  - Lines 208–221 (`Δ`, `Q`, Green's formula): `graphLaplacian`, `energyBilin`, `energyForm`,
    `finsum_vertexWeight_mul_graphLaplacian`, `finsum_vertexWeight_mul_graphLaplacian_comm`.
  - Lines 246–257 (`Δ_K`): `restrictLaplacian`, `restrictLaplacian_eq_sub_restrictTransOp`.
  - Line 308 (exhaustions of `V`): `IsExhaustion`, `exists_isExhaustion`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_17344

/-! ### Graph Laplacians and energy forms: algebraic definitions -/

section AlgebraicLaplacianAndEnergy

variable {V K : Type*} [Field K]

/-- The normalized graph Laplacian `Δ f (x) = b(x)⁻¹ * ∑ᶠ y, b x y * (f x - f y)`. -/
noncomputable def graphLaplacian (b : V → V → K) (f : V → K) (x : V) : K :=
  (vertexWeight b x)⁻¹ * ∑ᶠ y, b x y * (f x - f y)

theorem graphLaplacian_def (b : V → V → K) (f : V → K) (x : V) :
    graphLaplacian b f x = (vertexWeight b x)⁻¹ * ∑ᶠ y, b x y * (f x - f y) := by rfl

/-- Restricted (Dirichlet) graph Laplacian `Δ_U = π_U ∘ Δ ∘ ι_U` on `U → K`. -/
noncomputable def restrictLaplacian (b : V → V → K) (U : Set V) : (U → K) → (U → K) :=
  restrictOp U (graphLaplacian b)

theorem restrictLaplacian_def (b : V → V → K) (U : Set V) :
    restrictLaplacian b U = restrictOp U (graphLaplacian b) := by rfl

@[simp, grind =]
theorem restrictLaplacian_apply (b : V → V → K) (U : Set V) (g : U → K) (x : U) :
    restrictLaplacian b U g x = graphLaplacian b (extZero U g) x := by
  simp [restrictLaplacian_def]

@[simp] theorem graphLaplacian_zero (b : V → V → K) (x : V) : graphLaplacian b 0 x = 0 := by
  simp [graphLaplacian_def]

@[simp] theorem graphLaplacian_const (b : V → V → K) (c : K) (x : V) :
    graphLaplacian b (fun _ ↦ c) x = 0 := by simp [graphLaplacian_def]

/-- Scalar-multiplication linearity of `graphLaplacian`. -/
theorem graphLaplacian_smul (b : V → V → K) (c : K) (f : V → K) (x : V) :
    graphLaplacian b (c • f) x = c * graphLaplacian b f x := by
  rw [graphLaplacian_def, graphLaplacian_def]
  have heq : (fun y ↦ b x y * ((c • f) x - (c • f) y)) =
      fun y ↦ c * (b x y * (f x - f y)) := by ext y; simp [Pi.smul_apply]; ring
  rw [heq, ← mul_finsum]; ring

/-- Negation linearity of `graphLaplacian`. -/
theorem graphLaplacian_neg (b : V → V → K) (f : V → K) (x : V) :
    graphLaplacian b (-f) x = -graphLaplacian b f x := by
  simpa using graphLaplacian_smul b (-1 : K) f x

/-- Symmetric energy bilinear form
`Q(f, φ) = 2⁻¹ * ∑ᶠ p : V × V, b p.1 p.2 * (f p.1 - f p.2) * (φ p.1 - φ p.2)`. -/
noncomputable def energyBilin (b : V → V → K) (f φ : V → K) : K :=
  (2 : K)⁻¹ * ∑ᶠ p : V × V, b p.1 p.2 * (f p.1 - f p.2) * (φ p.1 - φ p.2)

theorem energyBilin_def (b : V → V → K) (f φ : V → K) :
    energyBilin b f φ =
      (2 : K)⁻¹ * ∑ᶠ p : V × V, b p.1 p.2 * (f p.1 - f p.2) * (φ p.1 - φ p.2) := by rfl

/-- Quadratic energy form `Q(φ) = Q(φ, φ)`. -/
noncomputable def energyForm (b : V → V → K) (φ : V → K) : K := energyBilin b φ φ
theorem energyForm_def (b : V → V → K) (φ : V → K) : energyForm b φ = energyBilin b φ φ := by rfl

/-- Expression of `energyForm b φ` with squared edge differences `(φ p.1 - φ p.2) ^ 2`. -/
theorem energyForm_eq_finsum_sq (b : V → V → K) (φ : V → K) :
    energyForm b φ = (2 : K)⁻¹ * ∑ᶠ p : V × V, b p.1 p.2 * (φ p.1 - φ p.2) ^ 2 := by
  rw [energyForm_def, energyBilin_def]; congr 1; exact finsum_congr fun _ ↦ by ring

/-- Symmetry `Q(f, φ) = Q(φ, f)` of the energy bilinear form. -/
theorem energyBilin_comm (b : V → V → K) (f φ : V → K) :
    energyBilin b f φ = energyBilin b φ f := by
  rw [energyBilin_def, energyBilin_def]; congr 1; exact finsum_congr fun _ ↦ by ring

/-- Left scalar-multiplication homogeneity of `energyBilin`. -/
theorem energyBilin_smul_left (b : V → V → K) (c : K) (f φ : V → K) :
    energyBilin b (c • f) φ = c * energyBilin b f φ := by
  rw [energyBilin_def, energyBilin_def]
  have heq : (fun p : V × V ↦ b p.1 p.2 * ((c • f) p.1 - (c • f) p.2) * (φ p.1 - φ p.2)) =
      fun p : V × V ↦ c * (b p.1 p.2 * (f p.1 - f p.2) * (φ p.1 - φ p.2)) := by
    ext p; simp [Pi.smul_apply]; ring
  rw [heq, ← mul_finsum]; ring

/-- Quadratic scaling `Q(c • φ) = c ^ 2 * Q(φ)` of `energyForm`. -/
theorem energyForm_smul (b : V → V → K) (c : K) (φ : V → K) :
    energyForm b (c • φ) = c ^ 2 * energyForm b φ := by
  rw [energyForm_def, energyBilin_smul_left, energyBilin_comm, energyBilin_smul_left,
    energyBilin_comm, ← energyForm_def]; ring

end AlgebraicLaplacianAndEnergy

/-! ### Finite-support bilinearity and connected exhaustions -/

section FiniteSupportAndBilinearity

variable {V K : Type*} [Field K] [LinearOrder K]

/-- Additivity of `graphLaplacian` on a locally finite weighted graph. -/
theorem graphLaplacian_add {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) (f g : V → K) (x : V) :
    graphLaplacian b (f + g) x = graphLaplacian b f x + graphLaplacian b g x := by
  have hfin := hasFiniteSupport_weight hb hlf x
  rw [graphLaplacian_def, graphLaplacian_def, graphLaplacian_def, ← mul_add]; congr 1
  have heq : (fun y ↦ b x y * ((f + g) x - (f + g) y)) =
      fun y ↦ b x y * (f x - f y) + b x y * (g x - g y) := by ext y; simp [Pi.add_apply]; ring
  rw [heq]
  exact finsum_add_distrib (hfin.subset fun _ hy ↦ left_ne_zero_of_mul hy)
    (hfin.subset fun _ hy ↦ left_ne_zero_of_mul hy)

/-- Subtraction linearity of `graphLaplacian` on a locally finite weighted graph. -/
theorem graphLaplacian_sub {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) (f g : V → K) (x : V) :
    graphLaplacian b (f - g) x = graphLaplacian b f x - graphLaplacian b g x := by
  rw [sub_eq_add_neg, graphLaplacian_add hb hlf, graphLaplacian_neg, sub_eq_add_neg]

private lemma support_energy_subset_product {b : V → V → K} (hb : IsWeightedGraph b)
    {S T : Set V} (hST : S ⊆ T) (hNb : ∀ x ∈ S, ∀ y, GraphAdj b x y → y ∈ T)
    {f φ : V → K} (hφS : Function.support φ ⊆ S) :
    Function.support (fun p : V × V ↦ b p.1 p.2 * (f p.1 - f p.2) * (φ p.1 - φ p.2)) ⊆
      T ×ˢ T := by
  intro p hp
  have hadj12 : GraphAdj b p.1 p.2 :=
    graphAdj_iff.mpr ((hb.nonneg p.1 p.2).lt_of_ne' (left_ne_zero_of_mul (left_ne_zero_of_mul hp)))
  have hφ_ne : φ p.1 ≠ 0 ∨ φ p.2 ≠ 0 := by
    by_contra hall; push Not at hall; exact hp (by simp [hall.1, hall.2])
  rcases hφ_ne with h1 | h2
  · exact ⟨hST (hφS h1), hNb p.1 (hφS h1) p.2 hadj12⟩
  · exact ⟨hNb p.2 (hφS h2) p.1 (hadj12.symm hb), hST (hφS h2)⟩

/-- Whenever `φ` has finite support on a locally finite weighted graph, the integrand of
`energyBilin b f φ` has finite support on `V × V` for every `f : V → K`. -/
theorem hasFiniteSupport_energyIntegrand {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) (f : V → K) {φ : V → K} (hφ : (Function.support φ).Finite) :
    Function.HasFiniteSupport
      (fun p : V × V ↦ b p.1 p.2 * (f p.1 - f p.2) * (φ p.1 - φ p.2)) := by
  classical
  let T : Finset V := hφ.toFinset ∪ hφ.toFinset.biUnion fun x ↦ (hlf.finite_adj x).toFinset
  refine (T ×ˢ T : Finset (V × V)).finite_toSet.subset ?_
  rw [Finset.coe_product]
  exact support_energy_subset_product hb
    (fun x hx ↦ Finset.mem_coe.mpr (Finset.mem_union_left _ (hφ.mem_toFinset.mpr hx)))
    (fun x hx y hy ↦ Finset.mem_coe.mpr (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨x, hφ.mem_toFinset.mpr hx, (hlf.finite_adj x).mem_toFinset.mpr hy⟩)))
    Set.Subset.rfl

/-- Left additivity of `energyBilin` when the right argument has finite support. -/
theorem energyBilin_add_left {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) (f₁ f₂ : V → K) {φ : V → K}
    (hφ : (Function.support φ).Finite) :
    energyBilin b (f₁ + f₂) φ = energyBilin b f₁ φ + energyBilin b f₂ φ := by
  rw [energyBilin_def, energyBilin_def, energyBilin_def, ← mul_add]; congr 1
  have heq : (fun p : V × V ↦ b p.1 p.2 * ((f₁ + f₂) p.1 - (f₁ + f₂) p.2) * (φ p.1 - φ p.2)) =
      fun p : V × V ↦ b p.1 p.2 * (f₁ p.1 - f₁ p.2) * (φ p.1 - φ p.2) +
        b p.1 p.2 * (f₂ p.1 - f₂ p.2) * (φ p.1 - φ p.2) := by ext p; simp [Pi.add_apply]; ring
  rw [heq]
  exact finsum_add_distrib (hasFiniteSupport_energyIntegrand hb hlf f₁ hφ)
    (hasFiniteSupport_energyIntegrand hb hlf f₂ hφ)

/-- Left subtraction linearity of `energyBilin` when the right argument has finite support. -/
theorem energyBilin_sub_left {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) (f₁ f₂ : V → K) {φ : V → K}
    (hφ : (Function.support φ).Finite) :
    energyBilin b (f₁ - f₂) φ = energyBilin b f₁ φ - energyBilin b f₂ φ := by
  rw [sub_eq_add_neg, show -f₂ = (-1 : K) • f₂ by ext; simp,
    energyBilin_add_left hb hlf f₁ _ hφ, energyBilin_smul_left]; ring

/-- Quadratic expansion `Q(f + g) = Q(f) + 2 Q(f, g) + Q(g)` for finitely supported `f, g`. -/
theorem energyForm_add {b : V → V → K} (hb : IsWeightedGraph b) (hlf : IsLocallyFiniteGraph b)
    {f g : V → K} (hf : (Function.support f).Finite) (hg : (Function.support g).Finite) :
    energyForm b (f + g) = energyForm b f + 2 * energyBilin b f g + energyForm b g := by
  have hfg : (Function.support (f + g)).Finite :=
    (hf.union hg).subset (Function.support_add f g)
  rw [energyForm_def, energyBilin_add_left hb hlf f g hfg,
    energyBilin_comm b f (f + g), energyBilin_add_left hb hlf f g hf,
    energyBilin_comm b g (f + g), energyBilin_add_left hb hlf f g hg,
    energyBilin_comm b g f, ← energyForm_def, ← energyForm_def]; ring

/-- Quadratic expansion `Q(f - g) = Q(f) - 2 Q(f, g) + Q(g)` for finitely supported `f, g`. -/
theorem energyForm_sub {b : V → V → K} (hb : IsWeightedGraph b) (hlf : IsLocallyFiniteGraph b)
    {f g : V → K} (hf : (Function.support f).Finite) (hg : (Function.support g).Finite) :
    energyForm b (f - g) = energyForm b f - 2 * energyBilin b f g + energyForm b g := by
  have hng : (Function.support (-g)).Finite := by simpa using hg
  rw [sub_eq_add_neg, energyForm_add hb hlf hf hng,
    show -g = (-1 : K) • g by ext; simp, energyBilin_comm, energyBilin_smul_left,
    energyBilin_comm, energyForm_smul]; ring

/-- An exhaustion `(K_n)` of `V` with respect to `b` is a monotone sequence of finite connected
subsets whose union is `Set.univ`. -/
def IsExhaustion (b : V → V → K) (Kseq : ℕ → Set V) : Prop :=
  Monotone Kseq ∧ (∀ n, (Kseq n).Finite) ∧ (∀ n, IsConnectedSubset b (Kseq n)) ∧
    (⋃ n, Kseq n) = Set.univ

theorem isExhaustion_def (b : V → V → K) (Kseq : ℕ → Set V) :
    IsExhaustion b Kseq = (Monotone Kseq ∧ (∀ n, (Kseq n).Finite) ∧
      (∀ n, IsConnectedSubset b (Kseq n)) ∧ (⋃ n, Kseq n) = Set.univ) := by rfl

theorem isExhaustion_iff {b : V → V → K} {Kseq : ℕ → Set V} :
    IsExhaustion b Kseq ↔ Monotone Kseq ∧ (∀ n, (Kseq n).Finite) ∧
      (∀ n, IsConnectedSubset b (Kseq n)) ∧ (⋃ n, Kseq n) = Set.univ := .rfl

theorem IsExhaustion.monotone {b : V → V → K} {Kseq : ℕ → Set V} (hEx : IsExhaustion b Kseq) :
    Monotone Kseq := hEx.1

theorem IsExhaustion.finite {b : V → V → K} {Kseq : ℕ → Set V} (hEx : IsExhaustion b Kseq)
    (n : ℕ) : (Kseq n).Finite := hEx.2.1 n

theorem IsExhaustion.isConnectedSubset {b : V → V → K} {Kseq : ℕ → Set V}
    (hEx : IsExhaustion b Kseq) (n : ℕ) : IsConnectedSubset b (Kseq n) := hEx.2.2.1 n

theorem IsExhaustion.iUnion_eq_univ {b : V → V → K} {Kseq : ℕ → Set V}
    (hEx : IsExhaustion b Kseq) : (⋃ n, Kseq n) = Set.univ := hEx.2.2.2

theorem IsExhaustion.exists_mem {b : V → V → K} {Kseq : ℕ → Set V}
    (hEx : IsExhaustion b Kseq) (x : V) : ∃ n, x ∈ Kseq n :=
  Set.mem_iUnion.mp (hEx.iUnion_eq_univ ▸ Set.mem_univ x)

/-- Every finite subset `S : Set V` is eventually contained in `Kseq N` along an exhaustion. -/
theorem IsExhaustion.exists_subset {b : V → V → K} {Kseq : ℕ → Set V}
    (hEx : IsExhaustion b Kseq) {S : Set V} (hS : S.Finite) :
    ∃ N, S ⊆ Kseq N := by
  classical
  choose idx hidx using fun x : V ↦ hEx.exists_mem x
  refine ⟨hS.toFinset.sup idx, fun x hx ↦ ?_⟩
  exact hEx.monotone (Finset.le_sup (f := idx) (hS.mem_toFinset.mpr hx)) (hidx x)

/-- Every countable nonempty connected locally finite weighted graph admits an exhaustion. -/
theorem exists_isExhaustion [Countable V] [Nonempty V] {b : V → V → K}
    (hg : IsOrderedFieldGraph b) :
    ∃ Kseq : ℕ → Set V, IsExhaustion b Kseq := by
  obtain ⟨e, he⟩ := exists_surjective_nat V
  let x₀ : V := e 0
  choose len γ hγ0 hγlast hγpath using fun k : ℕ ↦ hg.isConnected.exists_path x₀ (e k)
  let Kseq : ℕ → Set V := fun n ↦ ⋃ k ≤ n, Set.range (γ k)
  refine ⟨Kseq, fun m n hmn x hx ↦ ?_, fun n ↦ ?_, fun n ↦ isConnectedSubset_iff.mpr ?_, ?_⟩
  · rcases Set.mem_iUnion₂.mp hx with ⟨k, hkm, hxk⟩
    exact Set.mem_iUnion₂.mpr ⟨k, hkm.trans hmn, hxk⟩
  · exact (Set.finite_le_nat n).biUnion fun k _ ↦ Set.finite_range (γ k)
  · have hprefix : ∀ (k : ℕ) (i : Fin (len k + 1)),
        ∃ (m : ℕ) (δ : Fin (m + 1) → V),
          δ 0 = x₀ ∧ δ (Fin.last m) = γ k i ∧ IsGraphPath b (Set.range (γ k)) δ := fun k i ↦
      ⟨i.1, fun j ↦ γ k ⟨j.1, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ j.2) i.2⟩,
        hγ0 k, rfl, isGraphPath_iff.mpr ⟨fun _ ↦ ⟨_, rfl⟩, fun j ↦
          (hγpath k).adj ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_lt_succ i.2)⟩⟩⟩
    intro x hx y hy
    rcases Set.mem_iUnion₂.mp hx with ⟨kx, hkx, ix, rfl⟩
    rcases Set.mem_iUnion₂.mp hy with ⟨ky, hky, iy, rfl⟩
    obtain ⟨mx, δx, hδx0, hδxlast, hδxpath⟩ := hprefix kx ix
    obtain ⟨my, δy, hδy0, hδylast, hδypath⟩ := hprefix ky iy
    have hrev : IsGraphPath b (Kseq n) (fun j ↦ δx j.rev) :=
      (hδxpath.reverse hg.isWeighted).mono (Set.subset_iUnion₂_of_subset kx hkx Set.Subset.rfl)
    have hfwd : IsGraphPath b (Kseq n) δy :=
      hδypath.mono (Set.subset_iUnion₂_of_subset ky hky Set.Subset.rfl)
    have hjoin : (fun j : Fin (mx + 1) ↦ δx j.rev) (Fin.last mx) = δy 0 := by
      simpa using hδx0.trans hδy0.symm
    refine ⟨mx + my, appendPath (fun j ↦ δx j.rev) δy, ?_, ?_, hrev.append hfwd hjoin⟩
    · simpa using hδxlast
    · rw [appendPath_last _ _ hjoin, hδylast]
  · refine Set.eq_univ_of_forall fun v ↦ ?_
    obtain ⟨n, rfl⟩ := he v
    exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion₂.mpr ⟨n, le_rfl, Fin.last (len n), hγlast n⟩⟩

end FiniteSupportAndBilinearity

/-! ### Green's formula, functional inequalities, and path resistance bounds -/

section GreenFormulaAndInequalities

variable {V K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Unconditional identity `b(x) * Δ f (x) = ∑ᶠ y, b x y * (f x - f y)` for any locally finite
weighted graph. -/
theorem vertexWeight_mul_graphLaplacian {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) (f : V → K) (x : V) :
    vertexWeight b x * graphLaplacian b f x = ∑ᶠ y, b x y * (f x - f y) := by
  rcases eq_or_ne (vertexWeight b x) 0 with h0 | hne
  · simp [h0, (vertexWeight_eq_zero_iff hb hlf x).mp h0]
  · rw [graphLaplacian_def, mul_inv_cancel_left₀ hne]

/-- Finite-sum formula for `b(x) * Δ f (x)`. -/
theorem vertexWeight_mul_graphLaplacian_eq_sum {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) (f : V → K) (x : V) :
    vertexWeight b x * graphLaplacian b f x =
      ∑ y ∈ (hlf.finite_adj x).toFinset, b x y * (f x - f y) := by
  rw [vertexWeight_mul_graphLaplacian hb hlf]
  refine finsum_eq_sum_of_support_subset _ fun y hy ↦ ?_
  rw [Set.Finite.coe_toFinset, Set.mem_ofPred_eq, graphAdj_iff]
  exact (hb.nonneg x y).lt_of_ne' (left_ne_zero_of_mul hy)

/-- When `vertexWeight b x ≠ 0`, `Δ f (x) = f x - P f (x)`. -/
theorem graphLaplacian_eq_sub_transOp {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) (f : V → K) {x : V} (hx : vertexWeight b x ≠ 0) :
    graphLaplacian b f x = f x - transOp b f x := by
  have hfin := hasFiniteSupport_weight hb hlf x
  rw [graphLaplacian_def]
  have hsub : (∑ᶠ y, b x y * (f x - f y)) = (∑ᶠ y, b x y * f x) - ∑ᶠ y, b x y * f y := by
    simp_rw [mul_sub]
    exact finsum_sub_distrib (hfin.subset fun _ hy ↦ left_ne_zero_of_mul hy)
      (hfin.subset fun _ hy ↦ left_ne_zero_of_mul hy)
  rw [hsub, ← finsum_mul, ← vertexWeight_def, mul_sub, inv_mul_cancel_left₀ hx,
    mul_finsum, transOp_def]
  congr 1; refine finsum_congr fun y ↦ ?_; rw [normWeight_def, div_eq_mul_inv]; ring

/-- On a nontrivial connected locally finite weighted graph, `Δ_U g (x) = g x - P_U g (x)`. -/
theorem restrictLaplacian_eq_sub_restrictTransOp [Nontrivial V] {b : V → V → K}
    (hg : IsOrderedFieldGraph b) (U : Set V) (g : U → K) (x : U) :
    restrictLaplacian b U g x = g x - restrictTransOp b U g x := by
  rw [restrictLaplacian_apply,
    graphLaplacian_eq_sub_transOp hg.isWeighted hg.isLocallyFinite _ (vertexWeight_pos hg x).ne',
    extZero_coe, restrictTransOp_def, restrictOp_apply]

/-- Nonnegativity `0 ≤ Q(φ)` of the energy form. -/
theorem energyForm_nonneg {b : V → V → K} (hb : IsWeightedGraph b) (φ : V → K) :
    0 ≤ energyForm b φ := by
  rw [energyForm_eq_finsum_sq]
  exact mul_nonneg (inv_nonneg.mpr zero_le_two)
    (finsum_nonneg fun p ↦ mul_nonneg (hb.nonneg p.1 p.2) (sq_nonneg _))

/-- Green's formula: for any `f : V → K` and finitely supported `φ : V → K`,
`∑ᶠ x, b(x) * φ(x) * Δ f (x) = Q(f, φ)`. -/
theorem finsum_vertexWeight_mul_graphLaplacian {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) (f : V → K) {φ : V → K} (hφ : (Function.support φ).Finite) :
    (∑ᶠ x, vertexWeight b x * φ x * graphLaplacian b f x) = energyBilin b f φ := by
  classical
  let T : Finset V := hφ.toFinset ∪ hφ.toFinset.biUnion fun x ↦ (hlf.finite_adj x).toFinset
  have hST : Function.support φ ⊆ (T : Set V) :=
    fun x hx ↦ Finset.mem_coe.mpr (Finset.mem_union_left _ (hφ.mem_toFinset.mpr hx))
  have hNb : ∀ x ∈ Function.support φ, ∀ y, GraphAdj b x y → y ∈ (T : Set V) :=
    fun x hx y hy ↦ Finset.mem_coe.mpr (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨x, hφ.mem_toFinset.mpr hx, (hlf.finite_adj x).mem_toFinset.mpr hy⟩))
  have hlhs : (∑ᶠ x, vertexWeight b x * φ x * graphLaplacian b f x) =
      ∑ x ∈ T, ∑ y ∈ T, b x y * (f x - f y) * φ x := by
    rw [finsum_eq_sum_of_support_subset _ (s := T)
      (fun x hx ↦ hST (right_ne_zero_of_mul (left_ne_zero_of_mul hx)))]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx0 : φ x = 0
    · simp [hx0]
    · calc vertexWeight b x * φ x * graphLaplacian b f x
          = (vertexWeight b x * graphLaplacian b f x) * φ x := by ring
        _ = (∑ y ∈ T, b x y * (f x - f y)) * φ x := by
            rw [vertexWeight_mul_graphLaplacian hb hlf]; congr 1
            exact finsum_eq_sum_of_support_subset _ fun y hy ↦
              hNb x hx0 y (graphAdj_iff.mpr ((hb.nonneg x y).lt_of_ne' (left_ne_zero_of_mul hy)))
        _ = ∑ y ∈ T, b x y * (f x - f y) * φ x := Finset.sum_mul _ _ _
  have hrhs : energyBilin b f φ =
      (2 : K)⁻¹ * ∑ x ∈ T, ∑ y ∈ T, b x y * (f x - f y) * (φ x - φ y) := by
    rw [energyBilin_def, finsum_eq_sum_of_support_subset _ (s := T ×ˢ T)
      (by rw [Finset.coe_product]; exact support_energy_subset_product hb hST hNb Set.Subset.rfl),
      Finset.sum_product]
  rw [hlhs, hrhs]
  have hswap : (∑ x ∈ T, ∑ y ∈ T, b x y * (f x - f y) * φ y) =
      - ∑ x ∈ T, ∑ y ∈ T, b x y * (f x - f y) * φ x := by
    calc (∑ x ∈ T, ∑ y ∈ T, b x y * (f x - f y) * φ y)
        = ∑ x ∈ T, ∑ y ∈ T, b y x * (f y - f x) * φ x := Finset.sum_comm
      _ = ∑ x ∈ T, ∑ y ∈ T, -(b x y * (f x - f y) * φ x) :=
          Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by rw [hb.symm y x]; ring
      _ = - ∑ x ∈ T, ∑ y ∈ T, b x y * (f x - f y) * φ x := by simp [Finset.sum_neg_distrib]
  have hdiff : (∑ x ∈ T, ∑ y ∈ T, b x y * (f x - f y) * (φ x - φ y)) =
      2 * ∑ x ∈ T, ∑ y ∈ T, b x y * (f x - f y) * φ x := by
    have hsub : (∑ x ∈ T, ∑ y ∈ T, b x y * (f x - f y) * (φ x - φ y)) =
        (∑ x ∈ T, ∑ y ∈ T, b x y * (f x - f y) * φ x) -
          ∑ x ∈ T, ∑ y ∈ T, b x y * (f x - f y) * φ y := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hsub, hswap]; ring
  rw [hdiff, inv_mul_cancel_left₀ (two_ne_zero : (2 : K) ≠ 0)]

/-- Symmetric Green's formula when both `f` and `φ` have finite support. -/
theorem finsum_vertexWeight_mul_graphLaplacian_comm {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {f φ : V → K} (hf : (Function.support f).Finite)
    (hφ : (Function.support φ).Finite) :
    (∑ᶠ x, vertexWeight b x * φ x * graphLaplacian b f x) =
      ∑ᶠ x, vertexWeight b x * f x * graphLaplacian b φ x := by
  rw [finsum_vertexWeight_mul_graphLaplacian hb hlf f hφ, energyBilin_comm,
    finsum_vertexWeight_mul_graphLaplacian hb hlf φ hf]

/-- `x ↦ Δ v (x) * b(x)` has finite support whenever `v` has finite support. -/
theorem hasFiniteSupport_graphLaplacian_mul_vertexWeight {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {v : V → K} (hv : (Function.support v).Finite) :
    Function.HasFiniteSupport (fun x ↦ graphLaplacian b v x * vertexWeight b x) := by
  classical
  let T : Finset V := hv.toFinset ∪ hv.toFinset.biUnion fun z ↦ (hlf.finite_adj z).toFinset
  refine T.finite_toSet.subset fun x hx ↦ ?_
  rw [Finset.mem_coe]; by_contra hxT; apply hx
  change graphLaplacian b v x * vertexWeight b x = 0
  rw [mul_comm, vertexWeight_mul_graphLaplacian hb hlf]
  refine finsum_eq_zero_of_forall_eq_zero fun y ↦ ?_
  rcases eq_or_ne (b x y) 0 with h0 | hby
  · simp [h0]
  · have hadj : GraphAdj b y x := (graphAdj_iff.mpr ((hb.nonneg x y).lt_of_ne' hby)).symm hb
    have hx0 : v x = 0 := by
      by_contra hvx; exact hxT (Finset.mem_union_left _ (hv.mem_toFinset.mpr hvx))
    have hy0 : v y = 0 := by
      by_contra hvy
      exact hxT (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨y, hv.mem_toFinset.mpr hvy,
          (hlf.finite_adj y).mem_toFinset.mpr hadj⟩))
    simp [hx0, hy0]

/-- Divergence theorem `∑ᶠ x, Δ v (x) * b(x) = 0` for finitely supported `v : V → K`. -/
theorem finsum_graphLaplacian_mul_vertexWeight_eq_zero {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {v : V → K} (hv : (Function.support v).Finite) :
    (∑ᶠ x, graphLaplacian b v x * vertexWeight b x) = 0 := by
  classical
  have hfin := hasFiniteSupport_graphLaplacian_mul_vertexWeight hb hlf hv
  let S := hfin.toFinset ∪ hv.toFinset
  let T : Finset V := S ∪ S.biUnion fun z ↦ (hlf.finite_adj z).toFinset
  let φ : V → K := fun x ↦ if x ∈ T then 1 else 0
  have hφ : (Function.support φ).Finite := T.finite_toSet.subset fun x hx ↦ by
    rw [Finset.mem_coe]; by_contra hxT
    rw [Function.mem_support] at hx; exact hx (by simp [φ, hxT])
  have hgreen := finsum_vertexWeight_mul_graphLaplacian hb hlf v hφ
  have hlhs : (∑ᶠ x, vertexWeight b x * φ x * graphLaplacian b v x) =
      ∑ᶠ x, graphLaplacian b v x * vertexWeight b x := by
    refine finsum_congr fun x ↦ ?_
    by_cases hx : graphLaplacian b v x * vertexWeight b x = 0
    · calc vertexWeight b x * φ x * graphLaplacian b v x
          = φ x * (graphLaplacian b v x * vertexWeight b x) := by ring
        _ = 0 := by rw [hx, mul_zero]
        _ = graphLaplacian b v x * vertexWeight b x := hx.symm
    · have hxT : x ∈ T :=
        Finset.mem_union_left _ (Finset.mem_union_left _ (hfin.mem_toFinset.mpr hx))
      simp [φ, hxT, mul_comm]
  have hrhs : energyBilin b v φ = 0 := by
    rw [energyBilin_def]
    suffices ∀ p : V × V, b p.1 p.2 * (v p.1 - v p.2) * (φ p.1 - φ p.2) = 0 by simp [this]
    intro p
    rcases eq_or_ne (b p.1 p.2) 0 with h0 | hbp
    · simp [h0]
    · by_cases hv12 : v p.1 = 0 ∧ v p.2 = 0
      · simp [hv12.1, hv12.2]
      · have hadj : GraphAdj b p.1 p.2 := graphAdj_iff.mpr ((hb.nonneg p.1 p.2).lt_of_ne' hbp)
        have hpT : p.1 ∈ T ∧ p.2 ∈ T := by
          by_cases hv1 : v p.1 ≠ 0
          · have hS1 : p.1 ∈ S := Finset.mem_union_right _ (hv.mem_toFinset.mpr hv1)
            exact ⟨Finset.mem_union_left _ hS1, Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨p.1, hS1, (hlf.finite_adj p.1).mem_toFinset.mpr hadj⟩)⟩
          · push Not at hv1
            have hS2 : p.2 ∈ S := Finset.mem_union_right _
              (hv.mem_toFinset.mpr fun hv2 ↦ hv12 ⟨hv1, hv2⟩)
            exact ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨p.2, hS2, (hlf.finite_adj p.2).mem_toFinset.mpr (hadj.symm hb)⟩),
              Finset.mem_union_left _ hS2⟩
        simp [φ, hpT.1, hpT.2]
  rwa [hlhs, hrhs] at hgreen

/-- For finitely supported `φ`, `Q(φ) = 0` if and only if `φ` is constant across every edge. -/
theorem energyForm_eq_zero_iff {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {φ : V → K} (hφ : (Function.support φ).Finite) :
    energyForm b φ = 0 ↔ ∀ x y, GraphAdj b x y → φ x = φ y := by
  have hfin : Function.HasFiniteSupport (fun p : V × V ↦ b p.1 p.2 * (φ p.1 - φ p.2) ^ 2) :=
    (hasFiniteSupport_energyIntegrand hb hlf φ hφ).subset fun p hp ↦ by
      rw [Function.mem_support] at hp ⊢; intro h0; exact hp (by linear_combination h0)
  rw [energyForm_eq_finsum_sq, finsum_eq_sum _ hfin, mul_eq_zero,
    inv_eq_zero, or_iff_right (two_ne_zero : (2 : K) ≠ 0),
    Finset.sum_eq_zero_iff_of_nonneg (fun p _ ↦ mul_nonneg (hb.nonneg p.1 p.2) (sq_nonneg _))]
  refine ⟨fun h x y hadj ↦ ?_, fun h p _ ↦ ?_⟩
  · by_contra hne
    have hnz := mul_ne_zero (graphAdj_iff.mp hadj).ne' (pow_ne_zero 2 (sub_ne_zero.mpr hne))
    exact hnz (h (x, y) (hfin.mem_toFinset.mpr hnz))
  · rcases eq_or_ne (b p.1 p.2) 0 with h0 | hbp
    · simp [h0]
    · simp [h p.1 p.2 (graphAdj_iff.mpr ((hb.nonneg p.1 p.2).lt_of_ne' hbp))]

/-- Cauchy–Schwarz inequality `Q(f, φ)^2 ≤ Q(f) * Q(φ)` over any ordered field `K`. -/
theorem energyBilin_sq_le {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {f φ : V → K} (hf : (Function.support f).Finite)
    (hφ : (Function.support φ).Finite) :
    (energyBilin b f φ) ^ 2 ≤ energyForm b f * energyForm b φ := by
  rcases eq_or_ne (energyForm b φ) 0 with h0 | hne
  · have hconst := (energyForm_eq_zero_iff hb hlf hφ).mp h0
    have hbil : energyBilin b f φ = 0 := by
      rw [energyBilin_def]
      suffices ∀ p : V × V, b p.1 p.2 * (f p.1 - f p.2) * (φ p.1 - φ p.2) = 0 by simp [this]
      intro p
      rcases eq_or_ne (b p.1 p.2) 0 with hb0 | hbp
      · simp [hb0]
      · simp [hconst p.1 p.2 (graphAdj_iff.mpr ((hb.nonneg p.1 p.2).lt_of_ne' hbp))]
    simp [hbil, h0]
  · have hpos : 0 < energyForm b φ := (energyForm_nonneg hb φ).lt_of_ne' hne
    let t : K := energyBilin b f φ / energyForm b φ
    have htφ : (Function.support (t • φ)).Finite :=
      hφ.subset fun x hx h0 ↦ hx (by simp [Pi.smul_apply, h0])
    have hnn : 0 ≤ energyForm b (f - t • φ) := energyForm_nonneg hb _
    rw [energyForm_sub hb hlf hf htφ, energyBilin_comm, energyBilin_smul_left,
      energyBilin_comm, energyForm_smul] at hnn
    have hmul := mul_le_mul_of_nonneg_right hnn hpos.le
    dsimp [t] at hmul; field_simp [hpos.ne'] at hmul; linarith

/-- Young's inequality `|Q(f, φ)| ≤ 2⁻¹ * (η * Q(f) + η⁻¹ * Q(φ))` for `0 < η`. -/
theorem abs_energyBilin_le_young {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {f φ : V → K} (hf : (Function.support f).Finite)
    (hφ : (Function.support φ).Finite) {η : K} (hη : 0 < η) :
    |energyBilin b f φ| ≤ (2 : K)⁻¹ * (η * energyForm b f + η⁻¹ * energyForm b φ) := by
  have hηf : (Function.support (η • f)).Finite :=
    hf.subset fun x hx h0 ↦ hx (by simp [Pi.smul_apply, h0])
  have hminus := energyForm_nonneg hb (η • f - φ)
  have hplus := energyForm_nonneg hb (η • f + φ)
  rw [energyForm_sub hb hlf hηf hφ, energyBilin_smul_left, energyForm_smul] at hminus
  rw [energyForm_add hb hlf hηf hφ, energyBilin_smul_left, energyForm_smul] at hplus
  have hm' : 0 ≤ η * energyForm b f - 2 * energyBilin b f φ + η⁻¹ * energyForm b φ := by
    have h := mul_le_mul_of_nonneg_left hminus (inv_nonneg.mpr hη.le)
    rw [mul_zero] at h
    have hid : η⁻¹ * (η ^ 2 * energyForm b f - 2 * (η * energyBilin b f φ) + energyForm b φ) =
        η * energyForm b f - 2 * energyBilin b f φ + η⁻¹ * energyForm b φ := by
      field_simp [hη.ne']
    rwa [hid] at h
  have hp' : 0 ≤ η * energyForm b f + 2 * energyBilin b f φ + η⁻¹ * energyForm b φ := by
    have h := mul_le_mul_of_nonneg_left hplus (inv_nonneg.mpr hη.le)
    rw [mul_zero] at h
    have hid : η⁻¹ * (η ^ 2 * energyForm b f + 2 * (η * energyBilin b f φ) + energyForm b φ) =
        η * energyForm b f + 2 * energyBilin b f φ + η⁻¹ * energyForm b φ := by
      field_simp [hη.ne']
    rwa [hid] at h
  rw [abs_le]; constructor <;> linarith

/-- Young's inequality for the quadratic form:
`Q(f - φ) ≤ (1 + η) * Q(f) + (1 + η⁻¹) * Q(φ)` for `0 < η`. -/
theorem energyForm_sub_le_young {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {f φ : V → K} (hf : (Function.support f).Finite)
    (hφ : (Function.support φ).Finite) {η : K} (hη : 0 < η) :
    energyForm b (f - φ) ≤ (1 + η) * energyForm b f + (1 + η⁻¹) * energyForm b φ := by
  have hy := (neg_le_abs _).trans (abs_energyBilin_le_young hb hlf hf hφ hη)
  rw [energyForm_sub hb hlf hf hφ]; linarith

/-- Markov contraction for the energy form: if `|g x - g y| ≤ |f x - f y|` for all `x, y` and
`g` vanishes wherever `f` vanishes, then `Q(g) ≤ Q(f)` for finitely supported `f`. -/
theorem energyForm_le_of_abs_sub_le {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {f g : V → K} (hf : (Function.support f).Finite)
    (hsupp : ∀ x, f x = 0 → g x = 0) (hlip : ∀ x y, |g x - g y| ≤ |f x - f y|) :
    energyForm b g ≤ energyForm b f := by
  have hg : (Function.support g).Finite := hf.subset fun x hxg hfx ↦ hxg (hsupp x hfx)
  have hfin_f : Function.HasFiniteSupport (fun p : V × V ↦ b p.1 p.2 * (f p.1 - f p.2) ^ 2) :=
    (hasFiniteSupport_energyIntegrand hb hlf f hf).subset fun p hp ↦ by
      rw [Function.mem_support] at hp ⊢; intro h0; exact hp (by linear_combination h0)
  have hfin_g : Function.HasFiniteSupport (fun p : V × V ↦ b p.1 p.2 * (g p.1 - g p.2) ^ 2) :=
    (hasFiniteSupport_energyIntegrand hb hlf g hg).subset fun p hp ↦ by
      rw [Function.mem_support] at hp ⊢; intro h0; exact hp (by linear_combination h0)
  rw [energyForm_eq_finsum_sq, energyForm_eq_finsum_sq]
  refine mul_le_mul_of_nonneg_left (finsum_le_finsum hfin_g hfin_f fun p ↦ ?_)
    (inv_nonneg.mpr zero_le_two)
  refine mul_le_mul_of_nonneg_left ?_ (hb.nonneg p.1 p.2)
  rw [← sq_abs (g p.1 - g p.2), ← sq_abs (f p.1 - f p.2)]
  exact pow_le_pow_left₀ (abs_nonneg _) (hlip p.1 p.2) 2

/-- Truncating at `0` contracts the energy form: `Q(max 0 f) ≤ Q(f)`. -/
theorem energyForm_max_zero_le {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {f : V → K} (hf : (Function.support f).Finite) :
    energyForm b (fun x ↦ max 0 (f x)) ≤ energyForm b f := by
  refine energyForm_le_of_abs_sub_le hb hlf hf (fun x hx ↦ by simp [hx]) fun x y ↦ ?_
  have h1 := le_abs_self (f x - f y)
  have h2 := neg_le_abs (f x - f y)
  have h3 := abs_nonneg (f x - f y)
  rw [abs_le]
  rcases le_total 0 (f x) with hx | hx <;> rcases le_total 0 (f y) with hy | hy
  · rw [max_eq_right hx, max_eq_right hy]; constructor <;> linarith
  · rw [max_eq_right hx, max_eq_left hy]; constructor <;> linarith
  · rw [max_eq_left hx, max_eq_right hy]; constructor <;> linarith
  · rw [max_eq_left hx, max_eq_left hy]; constructor <;> linarith

/-- Single-edge energy bound `b x y * (f x - f y) ^ 2 ≤ Q(f)` for finitely supported `f : V → K`. -/
theorem mul_sq_sub_le_energyForm {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {f : V → K} (hf : (Function.support f).Finite) (x y : V) :
    b x y * (f x - f y) ^ 2 ≤ energyForm b f := by
  classical
  rcases eq_or_ne x y with rfl | hxy
  · simpa using energyForm_nonneg hb f
  · have hne_pair : ((x, y) : V × V) ≠ (y, x) := fun h ↦ hxy (congrArg Prod.fst h)
    have hfin : Function.HasFiniteSupport
        (fun p : V × V ↦ b p.1 p.2 * (f p.1 - f p.2) ^ 2) :=
      (hasFiniteSupport_energyIntegrand hb hlf f hf).subset fun p hp ↦ by
        rw [Function.mem_support] at hp ⊢; intro h0; exact hp (by linear_combination h0)
    let S : Finset (V × V) := {(x, y), (y, x)} ∪ hfin.toFinset
    have hsum_eq : (∑ᶠ p : V × V, b p.1 p.2 * (f p.1 - f p.2) ^ 2) =
        ∑ p ∈ S, b p.1 p.2 * (f p.1 - f p.2) ^ 2 :=
      finsum_eq_sum_of_support_subset _ fun p hp ↦
        Finset.mem_union_right _ (hfin.mem_toFinset.mpr hp)
    have hle : ∑ p ∈ ({(x, y), (y, x)} : Finset (V × V)), b p.1 p.2 * (f p.1 - f p.2) ^ 2 ≤
        ∑ p ∈ S, b p.1 p.2 * (f p.1 - f p.2) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        fun p _ _ ↦ mul_nonneg (hb.nonneg p.1 p.2) (sq_nonneg _)
    rw [Finset.sum_pair hne_pair, hb.symm y x] at hle
    rw [energyForm_eq_finsum_sq, hsum_eq]
    have h2 : 2 * (b x y * (f x - f y) ^ 2) ≤ ∑ p ∈ S, b p.1 p.2 * (f p.1 - f p.2) ^ 2 := by
      linarith [show (f y - f x) ^ 2 = (f x - f y) ^ 2 by ring]
    have hmul := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (zero_le_two : (0 : K) ≤ 2))
    rwa [inv_mul_cancel_left₀ (two_ne_zero : (2 : K) ≠ 0)] at hmul

/-- Single-edge squared difference bound `(f x - f y) ^ 2 ≤ (b x y)⁻¹ * Q(f)` across any edge
`GraphAdj b x y` for finitely supported `f : V → K`. -/
theorem sq_sub_le_inv_mul_energyForm {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {f : V → K} (hf : (Function.support f).Finite)
    {x y : V} (hadj : GraphAdj b x y) :
    (f x - f y) ^ 2 ≤ (b x y)⁻¹ * energyForm b f := by
  have hb_pos : 0 < b x y := graphAdj_iff.mp hadj
  have hmul := mul_le_mul_of_nonneg_left
    (mul_sq_sub_le_energyForm hb hlf hf x y) (inv_nonneg.mpr hb_pos.le)
  rwa [inv_mul_cancel_left₀ hb_pos.ne'] at hmul

private lemma fin_sum_sq_cauchy {m : ℕ} (d : Fin m → K) :
    (∑ i : Fin m, d i) ^ 2 ≤ (m : K) * ∑ i : Fin m, (d i) ^ 2 := by
  have hnn : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, (d i - d j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hexp : (∑ i : Fin m, ∑ j : Fin m, (d i - d j) ^ 2) =
      2 * (m : K) * (∑ i : Fin m, (d i) ^ 2) - 2 * (∑ i : Fin m, d i) ^ 2 := by
    have h1 : ∀ i : Fin m, ∑ j : Fin m, (d i - d j) ^ 2 =
        (m : K) * (d i) ^ 2 - 2 * d i * (∑ j : Fin m, d j) + ∑ j : Fin m, (d j) ^ 2 := fun i ↦ by
      have hterm : (fun j : Fin m ↦ (d i - d j) ^ 2) =
          fun j : Fin m ↦ (d i) ^ 2 - 2 * d i * d j + (d j) ^ 2 := by ext j; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  linarith

/-- Path resistance inequality: on a connected locally finite weighted graph, for every pair of
vertices `a, x` there is a nonnegative constant `R` independent of `f` such that
`(f a - f x)^2 ≤ R * Q(f)` for every finitely supported `f : V → K`. -/
theorem exists_path_resistance_bound {b : V → V → K} (hg : IsOrderedFieldGraph b) (a x : V) :
    ∃ R : K, 0 ≤ R ∧ ∀ f : V → K, (Function.support f).Finite →
      (f a - f x) ^ 2 ≤ R * energyForm b f := by
  obtain ⟨m, γ, hγ0, hγm, hpath⟩ := hg.isConnected.exists_path a x
  refine ⟨(m : K) * ∑ i : Fin m, (b (γ i.castSucc) (γ i.succ))⁻¹,
    mul_nonneg (Nat.cast_nonneg m)
      (Finset.sum_nonneg fun i _ ↦ inv_nonneg.mpr (hg.isWeighted.nonneg _ _)),
    fun f hf ↦ ?_⟩
  have hdiff : f (γ 0) - f (γ (Fin.last m)) =
      ∑ i : Fin m, (f (γ i.castSucc) - f (γ i.succ)) := by
    clear hγ0 hγm hpath
    induction m with
    | zero => simp
    | succ k ih =>
      have hih := ih (fun j ↦ γ j.castSucc)
      simp only [Fin.castSucc_zero, Fin.castSucc_succ] at hih
      rw [Fin.sum_univ_castSucc, ← hih, Fin.succ_last]
      ring
  rw [← hγ0, ← hγm, hdiff]
  calc (∑ i : Fin m, (f (γ i.castSucc) - f (γ i.succ))) ^ 2
      ≤ (m : K) * ∑ i : Fin m, (f (γ i.castSucc) - f (γ i.succ)) ^ 2 := fin_sum_sq_cauchy _
    _ ≤ (m : K) * ∑ i : Fin m, (b (γ i.castSucc) (γ i.succ))⁻¹ * energyForm b f :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦
            sq_sub_le_inv_mul_energyForm hg.isWeighted hg.isLocallyFinite hf (hpath.adj i))
          (Nat.cast_nonneg m)
    _ = ((m : K) * ∑ i : Fin m, (b (γ i.castSucc) (γ i.succ))⁻¹) * energyForm b f := by
        rw [← Finset.sum_mul, mul_assoc]

end GreenFormulaAndInequalities

end Papers.arxiv_2406_17344

end
