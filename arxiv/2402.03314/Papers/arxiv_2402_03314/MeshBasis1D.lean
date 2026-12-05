module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin Bacuta, Daniel Hayes, Tyler
   O'Grady, "Results on a Mixed Finite Element Approach for a Model Convection-Diffusion
   Problem", arXiv:2402.03314 (v1), https://arxiv.org/abs/2402.03314. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03314.ConvectionDiffusion1D

/-!
# Uniform-Mesh `C^0-P^1` Nodal Basis, Cell Slopes, and `P¹` Elliptic Projection Property

Nodal Kronecker delta, linear independence, basis, closedness, cell-wise constant slopes, and `a₀`
orthogonality of `u - u_I` to `M_h` for the uniform-mesh finite element spaces in Sections 4 and 5
of Constantin Bacuta, Daniel Hayes, and Tyler O'Grady,
*Results on a Mixed Finite Element Approach for a Model Convection-Diffusion Problem*
(`arXiv:2402.03314v1`).

## Main declarations

* `Papers.«arxiv-2402.03314».p1Expand`, `Papers.«arxiv-2402.03314».nodalPad`,
  `Papers.«arxiv-2402.03314».p1Basis`, `Papers.«arxiv-2402.03314».finrank_p1TrialSpace`:
  nodal expansion, linear independence, basis, and dimension `n - 1` of `p1TrialSpace n hn`.
* `Papers.«arxiv-2402.03314».p1CellSlope` and `Papers.«arxiv-2402.03314».gradient_p1Expand_ae`:
  cell-wise constant weak derivative `(c_{i+1} - c_i) / h` on `(x_i, x_{i+1})`.
* `Papers.«arxiv-2402.03314».dirichletInner_sub_p1InterpH10_eq_zero`: `a₀(u - u_I, v_h) = 0` for
  all `v_h ∈ p1TrialSpace n hn`.

## Source correspondence (`arXiv:2402.03314v1`, `AA-ResultsOnFE4CR.tex`)

* Uniform-mesh nodal basis and expansion (`L621–626`, `L640–643`, `L876`):
  `contRep_hatH10_meshNode`, `p1Expand`, `p1Basis`, `finrank_p1TrialSpace`.
* Cell-wise constant slopes and 1D `P¹` elliptic projection (`L914`, `L1102–1103`):
  `p1CellSlope`, `gradient_p1Expand_ae`, `dirichletInner_sub_p1InterpH10_eq_zero`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2402_03314

/-! ### Mesh Nodes, Cell Partition of Integrals, and Nodal Basis of `M_h` -/

/-- Mesh node `x_k = k / n` lies in `[0, 1]` for `0 ≤ k ≤ n` (`1 ≤ n`). -/
theorem meshNode_mem_Icc {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hk : k ≤ n) :
    meshNode n k ∈ Icc (0 : ℝ) 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  rw [meshNode_def, mem_Icc]
  exact ⟨by positivity, (div_le_one hn_pos).2 (by exact_mod_cast hk)⟩

/-- Mesh node `x_k` bundled as an element of `Icc (0 : ℝ) 1`. -/
def meshNodeIcc (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (hk : k ≤ n) : Icc (0 : ℝ) 1 :=
  ⟨meshNode n k, meshNode_mem_Icc hn hk⟩

@[simp]
theorem meshNodeIcc_coe (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (hk : k ≤ n) :
    (meshNodeIcc n hn k hk : ℝ) = meshNode n k := by
  rfl

@[simp]
theorem meshNode_zero (n : ℕ) : meshNode n 0 = 0 := by
  simp [meshNode_def]

/-- Right endpoint identity `x_n = 1` (`1 ≤ n`). -/
theorem meshNode_self {n : ℕ} (hn : 1 ≤ n) : meshNode n n = 1 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp [meshNode_def, hn0]

/-- Uniform mesh step identity `x_{k+1} - x_k = h`. -/
theorem meshNode_succ_sub (n k : ℕ) :
    meshNode n (k + 1) - meshNode n k = meshStep n := by
  rw [meshNode_eq_uniformMeshNode, meshNode_eq_uniformMeshNode, meshStep_eq_uniformMeshStep]
  exact Real.uniformMeshNode_succ_sub 0 1 n k

/-- Monotonicity of uniform mesh nodes `x_j ≤ x_k` for `j ≤ k`. -/
theorem meshNode_mono (n : ℕ) {j k : ℕ} (hjk : j ≤ k) :
    meshNode n j ≤ meshNode n k := by
  rw [meshNode_eq_uniformMeshNode, meshNode_eq_uniformMeshNode]
  exact Real.uniformMeshNode_mono zero_le_one n hjk

/-- Strict monotonicity of uniform mesh nodes `x_j < x_k` for `j < k` (`1 ≤ n`). -/
theorem meshNode_strictMono {n : ℕ} (hn : 1 ≤ n) {j k : ℕ} (hjk : j < k) :
    meshNode n j < meshNode n k := by
  rw [meshNode_eq_uniformMeshNode, meshNode_eq_uniformMeshNode]
  exact Real.uniformMeshNode_strictMono zero_lt_one hn hjk

/-- Partition of `∫₀¹ g(x) dx` into the sum of cell integrals
`∑_{i=0}^{n-1} ∫_{x_i}^{x_{i+1}} g`. -/
theorem intervalIntegral_zero_one_eq_sum_cells {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 1) (n : ℕ) (hn : 1 ≤ n) :
    ∫ x in (0 : ℝ)..1, g x =
      ∑ i : Fin n, ∫ x in meshNode n i.1..meshNode n (i.1 + 1), g x := by
  have hrec : ∀ k : ℕ, k ≤ n →
      ∫ x in (0 : ℝ)..meshNode n k, g x =
        ∑ i ∈ Finset.range k, ∫ x in meshNode n i..meshNode n (i + 1), g x := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih (by omega)]
      have h0k : (0 : ℝ) ≤ meshNode n k := (meshNode_mem_Icc hn (by omega)).1
      have hkk1 : meshNode n k ≤ meshNode n (k + 1) := meshNode_mono n (Nat.le_succ k)
      have hk11 : meshNode n (k + 1) ≤ 1 := (meshNode_mem_Icc hn hk).2
      have hint1 : IntervalIntegrable g volume 0 (meshNode n k) :=
        hg.mono_set (uIcc_subset_uIcc (by simp) (by simp [h0k, hk11.trans' hkk1]))
      have hint2 : IntervalIntegrable g volume (meshNode n k) (meshNode n (k + 1)) :=
        hg.mono_set (uIcc_subset_uIcc
          (by simp [h0k, hkk1.trans hk11]) (by simp [h0k.trans hkk1, hk11]))
      exact (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ ∫ x in meshNode n i..meshNode n (i + 1), g x),
    ← meshNode_self hn]
  exact hrec n le_rfl

/-- Nodal Kronecker delta `φ_{j+1}(x_k) = δ_{j+1, k}` (`L625`). -/
theorem contRep_hatH10_meshNode (n : ℕ) (hn : 1 ≤ n) (j : Fin (n - 1)) {k : ℕ} (hk : k ≤ n) :
    contRep (hatH10 n hn j) (meshNodeIcc n hn k hk) = if j.1 + 1 = k then 1 else 0 := by
  rw [contRep_hatH10, meshNodeIcc_coe, hatFun_apply, meshNode_eq_uniformMeshNode]
  exact Real.hatBasisFun_node zero_lt_one hn (j.1 + 1) k

/-- Nodal linear combination `∑_{j=0}^{n-2} c_j φ_{j+1} ∈ H¹₀(0, 1)` (`L642`). -/
def p1Expand (n : ℕ) (hn : 1 ≤ n) (c : Fin (n - 1) → ℝ) : H10Unit :=
  ∑ j : Fin (n - 1), c j • hatH10 n hn j

theorem p1Expand_def (n : ℕ) (hn : 1 ≤ n) (c : Fin (n - 1) → ℝ) :
    p1Expand n hn c = ∑ j : Fin (n - 1), c j • hatH10 n hn j := by
  rfl

/-- Every `p1Expand n hn c` belongs to `p1TrialSpace n hn`. -/
theorem p1Expand_mem (n : ℕ) (hn : 1 ≤ n) (c : Fin (n - 1) → ℝ) :
    p1Expand n hn c ∈ p1TrialSpace n hn := by
  rw [p1Expand_def, p1TrialSpace_def]
  exact sum_mem fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

@[simp]
theorem p1Expand_zero (n : ℕ) (hn : 1 ≤ n) : p1Expand n hn 0 = 0 := by
  simp [p1Expand_def]

/-- Additivity of `p1Expand`. -/
theorem p1Expand_add (n : ℕ) (hn : 1 ≤ n) (c d : Fin (n - 1) → ℝ) :
    p1Expand n hn (c + d) = p1Expand n hn c + p1Expand n hn d := by
  simp [p1Expand_def, add_smul, Finset.sum_add_distrib]

/-- Subtraction preservation of `p1Expand`. -/
theorem p1Expand_sub (n : ℕ) (hn : 1 ≤ n) (c d : Fin (n - 1) → ℝ) :
    p1Expand n hn (c - d) = p1Expand n hn c - p1Expand n hn d := by
  rw [p1Expand_def, p1Expand_def, p1Expand_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Pi.sub_apply, sub_smul]

/-- Scalar multiplication preservation of `p1Expand`. -/
theorem p1Expand_smul (n : ℕ) (hn : 1 ≤ n) (r : ℝ) (c : Fin (n - 1) → ℝ) :
    p1Expand n hn (r • c) = r • p1Expand n hn c := by
  simp [p1Expand_def, mul_smul, Finset.smul_sum]

/-- Zero-padded nodal values `(0, c_0, ..., c_{n-2}, 0)` at `k = 0, ..., n` (`L695`, `L894`). -/
def nodalPad (n : ℕ) (c : Fin (n - 1) → ℝ) (k : ℕ) : ℝ :=
  if hk : 1 ≤ k ∧ k ≤ n - 1 then c ⟨k - 1, by omega⟩ else 0

theorem nodalPad_def (n : ℕ) (c : Fin (n - 1) → ℝ) (k : ℕ) :
    nodalPad n c k = if hk : 1 ≤ k ∧ k ≤ n - 1 then c ⟨k - 1, by omega⟩ else 0 := by
  rfl

@[simp]
theorem nodalPad_zero_index (n : ℕ) (c : Fin (n - 1) → ℝ) : nodalPad n c 0 = 0 := by
  simp [nodalPad_def]

@[simp]
theorem nodalPad_self_index {n : ℕ} (hn : 1 ≤ n) (c : Fin (n - 1) → ℝ) :
    nodalPad n c n = 0 := by
  have hnot : ¬ (1 ≤ n ∧ n ≤ n - 1) := by omega
  simp [nodalPad_def, hnot]

@[simp]
theorem nodalPad_interior (n : ℕ) (c : Fin (n - 1) → ℝ) (j : Fin (n - 1)) :
    nodalPad n c (j.1 + 1) = c j := by
  rw [nodalPad_def]
  split_ifs with hok
  · congr 1
  · exfalso
    omega

/-- Pointwise evaluation of `contRep (p1Expand n hn c)` at any mesh node `x_k` (`0 ≤ k ≤ n`). -/
theorem contRep_p1Expand_meshNode (n : ℕ) (hn : 1 ≤ n) (c : Fin (n - 1) → ℝ)
    {k : ℕ} (hk : k ≤ n) :
    contRep (p1Expand n hn c) (meshNodeIcc n hn k hk) = nodalPad n c k := by
  rw [p1Expand_def]
  have hsum : ∀ s : Finset (Fin (n - 1)),
      contRep (∑ j ∈ s, c j • hatH10 n hn j) (meshNodeIcc n hn k hk) =
        ∑ j ∈ s, c j * contRep (hatH10 n hn j) (meshNodeIcc n hn k hk) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s has ih =>
      rw [Finset.sum_cons, Finset.sum_cons, contRep_add_apply, contRep_smul_apply, ih]
  rw [hsum]
  simp_rw [contRep_hatH10_meshNode n hn _ hk]
  rw [nodalPad_def]
  split_ifs with hki
  · let j₀ : Fin (n - 1) := ⟨k - 1, by omega⟩
    rw [Finset.sum_eq_single j₀]
    · have hj₀ : j₀.1 + 1 = k := by dsimp [j₀]; omega
      simp [hj₀, j₀]
    · intro j _ hjne
      have hjne' : j.1 + 1 ≠ k := by
        intro heq
        apply hjne
        ext
        dsimp [j₀]
        omega
      simp [hjne']
    · intro hmem
      exact absurd (Finset.mem_univ j₀) hmem
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hjne : j.1 + 1 ≠ k := by omega
    simp [hjne]

/-- Interior nodal evaluation `u_h(x_{j+1}) = c_j` (`L642`). -/
@[simp]
theorem contRep_p1Expand_interior (n : ℕ) (hn : 1 ≤ n) (c : Fin (n - 1) → ℝ) (j : Fin (n - 1)) :
    contRep (p1Expand n hn c) (meshNodeIcc n hn (j.1 + 1) (by omega)) = c j := by
  rw [contRep_p1Expand_meshNode n hn c (by omega), nodalPad_interior]

/-- Linear independence of the hat basis `{φ_1, ..., φ_{n-1}}` in `H¹₀(0, 1)`. -/
theorem linearIndependent_hatH10 (n : ℕ) (hn : 1 ≤ n) :
    LinearIndependent ℝ (hatH10 n hn) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h0 := congrArg (fun u ↦ contRep u (meshNodeIcc n hn (j.1 + 1) (by omega))) hc
  simpa [p1Expand_def] using (contRep_p1Expand_interior n hn c j).symm.trans h0

/-- The nodal basis `{φ_1, ..., φ_{n-1}}` of `p1TrialSpace n hn`. -/
def p1Basis (n : ℕ) (hn : 1 ≤ n) : Module.Basis (Fin (n - 1)) ℝ (p1TrialSpace n hn) :=
  (Module.Basis.span (linearIndependent_hatH10 n hn)).map
    (LinearEquiv.ofEq _ _ (p1TrialSpace_def n hn).symm)

@[simp]
theorem p1Basis_coe (n : ℕ) (hn : 1 ≤ n) (j : Fin (n - 1)) :
    (p1Basis n hn j : H10Unit) = hatH10 n hn j := by
  simp [p1Basis, Module.Basis.span_apply]

/-- Dimension formula `dim M_h = n - 1` (`L876`). -/
theorem finrank_p1TrialSpace (n : ℕ) (hn : 1 ≤ n) :
    Module.finrank ℝ (p1TrialSpace n hn) = n - 1 := by
  rw [Module.finrank_eq_card_basis (p1Basis n hn), Fintype.card_fin]

/-- Membership in `p1TrialSpace n hn` is equivalent to nodal expansion `p1Expand n hn c`. -/
theorem mem_p1TrialSpace_iff_exists_p1Expand {n : ℕ} {hn : 1 ≤ n} {u_h : H10Unit} :
    u_h ∈ p1TrialSpace n hn ↔ ∃ c : Fin (n - 1) → ℝ, u_h = p1Expand n hn c := by
  constructor
  · intro hu_h
    let c : Fin (n - 1) → ℝ := (p1Basis n hn).repr ⟨u_h, hu_h⟩
    refine ⟨c, ?_⟩
    have hrepr := ((p1Basis n hn).sum_repr ⟨u_h, hu_h⟩).symm
    rw [p1Expand_def]
    calc u_h = (Submodule.subtype (p1TrialSpace n hn)) ⟨u_h, hu_h⟩ := rfl
      _ = (Submodule.subtype (p1TrialSpace n hn)) (∑ j, c j • p1Basis n hn j) := by rw [hrepr]
      _ = ∑ j, c j • hatH10 n hn j := by simp [map_sum, map_smul]
  · rintro ⟨c, rfl⟩
    exact p1Expand_mem n hn c

/-- Finite-dimensionality of `p1TrialSpace n hn`. -/
theorem finiteDimensional_p1TrialSpace (n : ℕ) (hn : 1 ≤ n) :
    FiniteDimensional ℝ (p1TrialSpace n hn) := by
  rw [p1TrialSpace_def]
  exact Module.Finite.span_of_finite ℝ (Set.finite_range (hatH10 n hn))

/-- Closedness of `p1TrialSpace n hn` in `H¹₀(0, 1)`. -/
theorem isClosed_p1TrialSpace (n : ℕ) (hn : 1 ≤ n) :
    IsClosed (p1TrialSpace n hn : Set H10Unit) := by
  have := finiteDimensional_p1TrialSpace n hn
  exact (p1TrialSpace n hn).isClosed_of_finiteDimensional

/-- Finite-dimensionality of `pgTestSpace n hn`. -/
theorem finiteDimensional_pgTestSpace (n : ℕ) (hn : 1 ≤ n) :
    FiniteDimensional ℝ (pgTestSpace n hn) := by
  rw [pgTestSpace_def]
  exact Module.Finite.span_of_finite ℝ (Set.finite_range (pgTestBasisVec n hn))

/-- Closedness of `pgTestSpace n hn` in `H¹₀(0, 1)`. -/
theorem isClosed_pgTestSpace (n : ℕ) (hn : 1 ≤ n) :
    IsClosed (pgTestSpace n hn : Set H10Unit) := by
  have := finiteDimensional_pgTestSpace n hn
  exact (pgTestSpace n hn).isClosed_of_finiteDimensional

/-- Finite-dimensionality of `p2TestSpace n hn`. -/
theorem finiteDimensional_p2TestSpace (n : ℕ) (hn : 1 ≤ n) :
    FiniteDimensional ℝ (p2TestSpace n hn) := by
  rw [p2TestSpace_def]
  have := finiteDimensional_p1TrialSpace n hn
  have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range (bubbleH10 n hn))) :=
    Module.Finite.span_of_finite ℝ (Set.finite_range (bubbleH10 n hn))
  exact Submodule.finiteDimensional_sup _ _

/-- Closedness of `p2TestSpace n hn` in `H¹₀(0, 1)`. -/
theorem isClosed_p2TestSpace (n : ℕ) (hn : 1 ≤ n) :
    IsClosed (p2TestSpace n hn : Set H10Unit) := by
  have := finiteDimensional_p2TestSpace n hn
  exact (p2TestSpace n hn).isClosed_of_finiteDimensional

/-- For `2 ≤ n`, `p1TrialSpace n hn` is nontrivial (`dim M_h = n - 1 ≥ 1`). -/
theorem nontrivial_p1TrialSpace {n : ℕ} (hn2 : 2 ≤ n) (hn : 1 ≤ n) :
    Nontrivial (p1TrialSpace n hn) := by
  let j₀ : Fin (n - 1) := ⟨0, by omega⟩
  refine ⟨⟨p1Basis n hn j₀, 0, fun h ↦ ?_⟩⟩
  have h1 := congrArg (fun v : p1TrialSpace n hn ↦
    contRep v.1 (meshNodeIcc n hn 1 (by omega))) h
  have hval : contRep (hatH10 n hn j₀) (meshNodeIcc n hn 1 (by omega)) = 1 := by
    simpa [j₀] using contRep_hatH10_meshNode n hn j₀ (k := 1) (by omega)
  simp [p1Basis_coe, hval] at h1

/-! ### Cell-Wise Constant Gradient of `p1Expand` and `P¹` Elliptic Projection Property -/

/-- Constant slope `(c_{i+1} - c_i) / h = n (c_{i+1} - c_i)` on cell `(x_i, x_{i+1})` (`L914`). -/
def p1CellSlope (n : ℕ) (c : Fin (n - 1) → ℝ) (i : Fin n) : ℝ :=
  (n : ℝ) * (nodalPad n c (i.1 + 1) - nodalPad n c i.1)

theorem p1CellSlope_def (n : ℕ) (c : Fin (n - 1) → ℝ) (i : Fin n) :
    p1CellSlope n c i = (n : ℝ) * (nodalPad n c (i.1 + 1) - nodalPad n c i.1) := by
  rfl

private lemma sum_hatDerivFun_on_cell {n : ℕ} (hn : 1 ≤ n) (c : Fin (n - 1) → ℝ)
    (i : Fin n) {x : ℝ} (hx : x ∈ Ioo (meshNode n i.1) (meshNode n (i.1 + 1))) :
    (∑ j : Fin (n - 1), c j * hatDerivFun n (j.1 + 1) x) = p1CellSlope n c i := by
  have hterm : ∀ j : Fin (n - 1),
      c j * hatDerivFun n (j.1 + 1) x =
        (if j.1 = i.1 then c j * (n : ℝ) else 0) -
          (if j.1 + 1 = i.1 then c j * (n : ℝ) else 0) := by
    intro j
    rw [hatDerivFun_apply]
    have hj_sub : j.1 + 1 - 1 = j.1 := by omega
    rw [hj_sub]
    by_cases hji : j.1 = i.1
    · have hne2 : j.1 + 1 ≠ i.1 := by omega
      have hcond1 : meshNode n j.1 < x ∧ x < meshNode n (j.1 + 1) := by simpa [hji] using hx
      have hnot2 : ¬ (meshNode n (j.1 + 1) < x ∧ x < meshNode n (j.1 + 1 + 1)) := by
        intro h2
        linarith [hcond1.2, h2.1]
      split_ifs
      ring
    · by_cases hji2 : j.1 + 1 = i.1
      · have hnot1 : ¬ (meshNode n j.1 < x ∧ x < meshNode n (j.1 + 1)) := by
          intro h1
          have : x < meshNode n i.1 := by simpa [hji2] using h1.2
          exact lt_irrefl x (this.trans hx.1)
        have hcond2 : meshNode n (j.1 + 1) < x ∧ x < meshNode n (j.1 + 1 + 1) := by
          simpa [hji2] using hx
        split_ifs
        ring
      · have hnot1 : ¬ (meshNode n j.1 < x ∧ x < meshNode n (j.1 + 1)) := by
          intro h1
          have hlt : j.1 < i.1 + 1 ∧ i.1 < j.1 + 1 := by
            constructor
            · by_contra hge
              have hle := meshNode_mono n (not_lt.1 hge)
              linarith [hx.2, h1.1]
            · by_contra hge
              have hle := meshNode_mono n (not_lt.1 hge)
              linarith [hx.1, h1.2]
          omega
        have hnot2 : ¬ (meshNode n (j.1 + 1) < x ∧ x < meshNode n (j.1 + 1 + 1)) := by
          intro h2
          have hlt : j.1 + 1 < i.1 + 1 ∧ i.1 < j.1 + 2 := by
            constructor
            · by_contra hge
              have hle := meshNode_mono n (not_lt.1 hge)
              linarith [hx.2, h2.1]
            · by_contra hge
              have hle := meshNode_mono n (not_lt.1 hge)
              linarith [hx.1, h2.2]
          omega
        split_ifs
        ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hs1 : (∑ j : Fin (n - 1), if j.1 = i.1 then c j * (n : ℝ) else 0) =
      nodalPad n c (i.1 + 1) * (n : ℝ) := by
    by_cases hi : i.1 < n - 1
    · let j₀ : Fin (n - 1) := ⟨i.1, hi⟩
      rw [nodalPad_interior n c j₀, Finset.sum_eq_single j₀]
      · simp [j₀]
      · intro j _ hjne
        have hne : j.1 ≠ i.1 := fun h ↦ hjne (Fin.ext h)
        split_ifs with h
        · exact absurd h hne
        · rfl
      · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
    · have hi_eq : i.1 + 1 = n := by omega
      rw [hi_eq, nodalPad_self_index hn, zero_mul]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : j.1 ≠ i.1 := by omega
      split_ifs with h
      · exact absurd h hne
      · rfl
  have hs2 : (∑ j : Fin (n - 1), if j.1 + 1 = i.1 then c j * (n : ℝ) else 0) =
      nodalPad n c i.1 * (n : ℝ) := by
    by_cases hi : 1 ≤ i.1
    · let j₁ : Fin (n - 1) := ⟨i.1 - 1, by omega⟩
      have hj₁_eq : j₁.1 + 1 = i.1 := by dsimp [j₁]; omega
      rw [← hj₁_eq, nodalPad_interior n c j₁, Finset.sum_eq_single j₁]
      · simp
      · intro j _ hjne
        have hne : j.1 + 1 ≠ j₁.1 + 1 := fun h ↦ hjne (Fin.ext (by omega))
        split_ifs with h
        · exact absurd h hne
        · rfl
      · intro hmem; exact absurd (Finset.mem_univ j₁) hmem
    · have hi0 : i.1 = 0 := by omega
      rw [hi0, nodalPad_zero_index, zero_mul]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp
  rw [hs1, hs2, p1CellSlope_def]
  ring

/-- Almost-everywhere weak derivative of `p1Expand n hn c` on `(0, 1)`: on each open cell
`(x_i, x_{i+1})`, `(p1Expand n hn c)' = p1CellSlope n c i`. -/
theorem gradient_p1Expand_ae (n : ℕ) (hn : 1 ≤ n) (c : Fin (n - 1) → ℝ) :
    ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      ∀ i : Fin n, x ∈ Ioo (meshNode n i.1) (meshNode n (i.1 + 1)) →
        TauCeti.W1p.gradient (p1Expand n hn c : H1Unit) x = p1CellSlope n c i := by
  have hsum_ae : ∀ s : Finset (Fin (n - 1)),
      (TauCeti.W1p.gradient ((∑ j ∈ s, c j • hatH10 n hn j : H10Unit) : H1Unit) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun x ↦ ∑ j ∈ s, c j * hatDerivFun n (j.1 + 1) x := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      have h0 : TauCeti.W1p.gradient ((0 : H10Unit) : H1Unit) = 0 := by
        rw [Submodule.coe_zero, ← TauCeti.W1p.gradientL_apply, map_zero]
      simp only [Finset.sum_empty, h0]
      exact Lp.coeFn_zero _ _ _
    | cons a s has ih =>
      have hlin : TauCeti.W1p.gradient
          (((c a • hatH10 n hn a + ∑ j ∈ s, c j • hatH10 n hn j : H10Unit) : H1Unit)) =
          c a • TauCeti.W1p.gradient (hatH10 n hn a : H1Unit) +
            TauCeti.W1p.gradient ((∑ j ∈ s, c j • hatH10 n hn j : H10Unit) : H1Unit) := by
        rw [← TauCeti.W1p.gradientL_apply, Submodule.coe_add, Submodule.coe_smul,
          map_add, map_smul, TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradientL_apply]
      simp only [Finset.sum_cons, hlin]
      filter_upwards [Lp.coeFn_add (c a • TauCeti.W1p.gradient (hatH10 n hn a : H1Unit))
          (TauCeti.W1p.gradient ((∑ j ∈ s, c j • hatH10 n hn j : H10Unit) : H1Unit)),
        Lp.coeFn_smul (c a) (TauCeti.W1p.gradient (hatH10 n hn a : H1Unit)),
        gradient_hatH10_ae n hn a, ih] with x hadd hsmul hhat hih
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hsmul
      rw [hadd, hsmul, hhat, hih]
  filter_upwards [hsum_ae Finset.univ] with x hx i hxi
  rw [p1Expand_def, hx]
  exact sum_hatDerivFun_on_cell hn c i hxi

/-- Dirichlet inner product of any `u ∈ H¹₀(0, 1)` against `p1Expand n hn c` reduces to node
differences `∑_{i=0}^{n-1} slope_i * (u(x_{i+1}) - u(x_i))`. -/
theorem dirichletInner_p1Expand_right (n : ℕ) (hn : 1 ≤ n) (u : H10Unit) (c : Fin (n - 1) → ℝ) :
    dirichletInner u (p1Expand n hn c) =
      ∑ i : Fin n,
        p1CellSlope n c i *
          (contRep u (meshNodeIcc n hn (i.1 + 1) (by omega)) -
            contRep u (meshNodeIcc n hn i.1 (by omega))) := by
  have hint_prod : IntervalIntegrable
      (fun x ↦ TauCeti.W1p.gradient (u : H1Unit) x *
        TauCeti.W1p.gradient (p1Expand n hn c : H1Unit) x) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    have h1 := MeasureTheory.L2.integrable_inner (𝕜 := ℝ)
      (TauCeti.W1p.gradient (u : H1Unit)) (TauCeti.W1p.gradient (p1Expand n hn c : H1Unit))
    have h2 : Integrable
        (fun x ↦ TauCeti.W1p.gradient (u : H1Unit) x *
          TauCeti.W1p.gradient (p1Expand n hn c : H1Unit) x)
        (volume.restrict (Ioo (0 : ℝ) 1)) := by
      simpa [RCLike.inner_apply, mul_comm] using h1
    exact h2
  rw [dirichletInner_eq_integral, intervalIntegral_zero_one_eq_sum_cells hint_prod n hn]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hab : meshNode n i.1 ≤ meshNode n (i.1 + 1) := meshNode_mono n (Nat.le_succ i.1)
  have hsub_ioo : Ioo (meshNode n i.1) (meshNode n (i.1 + 1)) ⊆ Ioo (0 : ℝ) 1 := by
    intro x hx
    exact ⟨lt_of_le_of_lt (meshNode_mem_Icc hn (by omega)).1 hx.1,
      lt_of_lt_of_le hx.2 (meshNode_mem_Icc hn (by omega)).2⟩
  have hae_cell :
      (fun x ↦ TauCeti.W1p.gradient (u : H1Unit) x *
          TauCeti.W1p.gradient (p1Expand n hn c : H1Unit) x)
        =ᵐ[volume.restrict (Ioo (meshNode n i.1) (meshNode n (i.1 + 1)))]
      fun x ↦ TauCeti.W1p.gradient (u : H1Unit) x * p1CellSlope n c i := by
    have hae0 := ae_imp_of_ae_restrict (gradient_p1Expand_ae n hn c)
    change ∀ᵐ x ∂volume.restrict (Ioo (meshNode n i.1) (meshNode n (i.1 + 1))), _
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hae0] with x hx hxi
    rw [hx (hsub_ioo hxi) i hxi]
  have hftc := integral_gradient_eq_contRep_sub u (meshNodeIcc n hn i.1 (by omega))
    (meshNodeIcc n hn (i.1 + 1) (by omega))
  simp only [meshNodeIcc_coe] at hftc
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    integral_congr_ae hae_cell, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_mul_const, hftc, mul_comm]

/-- Nodal interpolant `p1InterpH10 n hn u` equals `p1Expand` with interior nodal values of `u`. -/
theorem p1InterpH10_eq_p1Expand (n : ℕ) (hn : 1 ≤ n) (u : H10Unit) :
    p1InterpH10 n hn u =
      p1Expand n hn (fun j ↦ contRep u (meshNodeIcc n hn (j.1 + 1) (by omega))) := by
  rw [p1InterpH10_def, p1Expand_def]
  rfl

/-- Exact nodal interpolation `u_I(x_k) = u(x_k)` at all mesh nodes `0 ≤ k ≤ n`. -/
theorem contRep_p1InterpH10_meshNode (n : ℕ) (hn : 1 ≤ n) (u : H10Unit) {k : ℕ} (hk : k ≤ n) :
    contRep (p1InterpH10 n hn u) (meshNodeIcc n hn k hk) =
      contRep u (meshNodeIcc n hn k hk) := by
  rw [p1InterpH10_eq_p1Expand, contRep_p1Expand_meshNode n hn _ hk, nodalPad_def]
  split_ifs with hki
  · congr 1
    apply Subtype.ext
    simp only [meshNodeIcc_coe]
    congr 1
    omega
  · rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · have h0 : meshNodeIcc n hn 0 hk = 0 := by apply Subtype.ext; simp
      rw [h0, contRep_zero]
    · have hkn : k = n := by omega
      have h1 : meshNodeIcc n hn k hk = 1 := by
        apply Subtype.ext
        simp [hkn, meshNode_self hn]
      rw [h1, contRep_one]

/-- **1D `P¹` Elliptic Projection Identity** (`L1102–1103`): `a₀(u - u_I, v_h) = 0` for all
`v_h ∈ p1TrialSpace n hn`. -/
theorem dirichletInner_sub_p1InterpH10_eq_zero (n : ℕ) (hn : 1 ≤ n) (u : H10Unit)
    {v_h : H10Unit} (hv_h : v_h ∈ p1TrialSpace n hn) :
    dirichletInner (u - p1InterpH10 n hn u) v_h = 0 := by
  rcases mem_p1TrialSpace_iff_exists_p1Expand.1 hv_h with ⟨c, rfl⟩
  rw [dirichletInner_p1Expand_right]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp [contRep_p1InterpH10_meshNode]

/-! ### Shared Uniform-Mesh Convection Matrix and `P¹` Load Vector -/

/-- The `(m × m)` skew-symmetric convection matrix `C` (`L656`) with `1/2` on the superdiagonal
(`i + 1 = j`), `-1/2` on the subdiagonal (`j + 1 = i`), and `0` elsewhere. -/
def convectionMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    if i.1 + 1 = j.1 then (1 / 2 : ℝ)
    else if j.1 + 1 = i.1 then -(1 / 2 : ℝ)
    else 0

theorem convectionMatrix_def (m : ℕ) :
    convectionMatrix m = Matrix.of fun i j ↦
      if i.1 + 1 = j.1 then (1 / 2 : ℝ)
      else if j.1 + 1 = i.1 then -(1 / 2 : ℝ)
      else 0 := by
  rfl

@[simp]
theorem convectionMatrix_apply (m : ℕ) (i j : Fin m) :
    convectionMatrix m i j =
      if i.1 + 1 = j.1 then (1 / 2 : ℝ)
      else if j.1 + 1 = i.1 then -(1 / 2 : ℝ)
      else 0 := by
  rfl

/-- The convection matrix `C` is skew-symmetric: `Cᵀ = -C`. -/
theorem transpose_convectionMatrix (m : ℕ) :
    (convectionMatrix m)ᵀ = -convectionMatrix m := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, convectionMatrix_apply]
  by_cases h1 : j.1 + 1 = i.1
  · have h2 : i.1 + 1 ≠ j.1 := by omega
    simp [h1, h2]
  · by_cases h2 : i.1 + 1 = j.1
    · simp [h1, h2]
    · simp [h1, h2]

/-- Standard `P¹` load vector `F_j = (f, φ_{j+1})` (`L652`). -/
def loadVec (n : ℕ) (hn : 1 ≤ n) (f : L2Unit) : Fin (n - 1) → ℝ :=
  fun j ↦ rhsFunctional f (hatH10 n hn j)

theorem loadVec_def (n : ℕ) (hn : 1 ≤ n) (f : L2Unit) :
    loadVec n hn f = fun j ↦ rhsFunctional f (hatH10 n hn j) := by
  rfl

@[simp]
theorem loadVec_apply (n : ℕ) (hn : 1 ≤ n) (f : L2Unit) (j : Fin (n - 1)) :
    loadVec n hn f j = rhsFunctional f (hatH10 n hn j) := by
  rfl

end Papers.arxiv_2402_03314

end
