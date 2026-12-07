module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Heinz H. Bauschke, Walaa M. Moursi, and Shambhavi Singh,
"Eckstein-Ferris-Pennanen-Robinson duality revisited: paramonotonicity, total Fenchel-Rockafellar
duality, and the Chambolle-Pock operator", arXiv:2412.11880v3 (arxivFinal.tex, Oct 28, 2025;
Optimization, 1-23 (2025), DOI 10.1080/02331934.2025.2577413), https://arxiv.org/abs/2412.11880.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 and
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2412_11880.Paramonotone

/-!
# Normal Cone Operators in EFPR Duality: Feasibility and Affine Subspaces

Specialization of Eckstein–Ferris–Pennanen–Robinson (EFPR) composite monotone inclusion duality to
convex normal cone operators $N_C$ on real Hilbert spaces:

1. **Paramonotonicity of convex normal cones**: identifying $N_C = \partial \iota_C$ proves that
   every convex normal cone operator is paramonotone.
2. **Two normal cone operators and split convex feasibility**: for subsets $U \subseteq X$ and
   $V \subseteq Y$ with $A = N_U$ and $B = N_V$, the primal solution set equals the split
   feasibility set $U \cap L^{-1}(V)$, and whenever $U \cap L^{-1}(V) \neq \varnothing$, the dual
   solution set satisfies $K = N_{V - L U}(0) = N_{\overline{V - L U}}(0)$, specializing to
   $V^\ominus \cap L^{-*}(U^\oplus)$ for cones, to $V^\perp \cap L^{-*}(U^\perp)$ for linear
   subspaces, and to $\{0\}$ under interior qualification conditions.
3. **Normal cone of an affine subspace with a paramonotone operator**: for an affine subspace
   $U \subseteq X$ with $A = N_U$ and a set-valued operator $B : Y \to \mathcal{P}(Y)$, explicit
   characterizations of $N_U$, $N_U^{-1}$, $(U - U)^\perp$, $Z$, $K$ (when $B$ is paramonotone),
   and the orthogonality $Z - Z \perp L^*(K)$.
4. **Planar non-vacuity benchmarks**: concrete instantiations on $\mathbb{R}^2$ (`EuclideanSpace ℝ
   (Fin 2)`) for boundary vs. interior conic feasibility on the nonnegative quadrant and for a
   shifted affine line coupled with a paramonotone operator.

## Main declarations

All declarations live in `Papers.arxiv_2412_11880`:

- **Paramonotonicity and normal-cone geometry**:
  `isParamonotone_convexNormalCone`, `convexNormalCone_zero_eq_polarCone`,
  `convexNormalCone_zero_eq_closure`, `convexNormalCone_eq_singleton_zero_of_mem_interior`,
  `coe_innerDual_eq_neg_polarCone`.
- **Two normal cone operators and feasibility**:
  `primalSol_convexNormalCone`, `traverseK_convexNormalCone`, `dualSol_convexNormalCone`,
  `dualSol_convexNormalCone_eq_closure`, `dualSol_convexNormalCone_id`,
  `dualSol_convexNormalCone_of_cone`, `dualSol_convexNormalCone_of_cone_neg_polarCone`,
  `dualSol_convexNormalCone_properCone`, `dualSol_convexNormalCone_submodule`,
  `dualSol_convexNormalCone_eq_singleton_zero`,
  `dualSol_convexNormalCone_eq_singleton_zero_of_inter_interior`,
  `dualSol_convexNormalCone_eq_singleton_zero_of_interior_inter`,
  `dualSol_convexNormalCone_eq_singleton_zero_of_zero_mem_interior`.
- **Normal cone operator of an affine subspace**:
  `span_sub_self_affineSubspace`, `orthogonal_span_sub_self_affineSubspace`,
  `convexNormalCone_affineSubspace_of_mem`, `convexNormalCone_affineSubspace_of_notMem`,
  `mem_convexNormalCone_affineSubspace_iff`, `opInv_convexNormalCone_affineSubspace_of_mem`,
  `opInv_convexNormalCone_affineSubspace_of_notMem`,
  `mem_opInv_convexNormalCone_affineSubspace_iff`, `primalSol_convexNormalCone_affineSubspace`,
  `primalSol_convexNormalCone_affineSubspace_subset`,
  `dualSol_convexNormalCone_affineSubspace_subset`, `dualSol_convexNormalCone_affineSubspace`,
  `inner_sub_primalSol_adjoint_dualSol_affineSubspace`.
- **Planar non-vacuity witnesses**:
  `planarConeFlipCLM`, `primalSol_nonnegOrthant_flip`, `dualSol_nonnegOrthant_flip`,
  `dualSol_nonnegOrthant_id`, `planarHorizontalLine`, `planarCoordProj1`,
  `primalSol_planarHorizontalLine`, `dualSol_planarHorizontalLine`,
  `planarHorizontalLine_orthogonality_witness`.

## Source correspondence

Formalizes Section 9 of `arXiv:2412.11880v3` (`arxivFinal.tex`,
October 28, 2025). Algebraic and geometric identities in `\label{t:feas}` and `\label{p:affpara}`
that hold without invoking standing closedness or convexity assumptions are stated at their natural
generality so every hypothesis in each signature is genuinely used:
- Subsection 9.1:
  - `isParamonotone_convexNormalCone` (identification $N_C = \partial \iota_C$ and
    paramonotonicity).
  - `\label{t:feasZ}`: `primalSol_convexNormalCone`.
  - `\label{t:feasK}` (and Douglas–Rachford remark): `traverseK_convexNormalCone`,
    `dualSol_convexNormalCone`, `dualSol_convexNormalCone_eq_closure`,
    `dualSol_convexNormalCone_id`.
  - `\label{t:feascones}`: `coe_innerDual_eq_neg_polarCone`, `dualSol_convexNormalCone_of_cone`,
    `dualSol_convexNormalCone_of_cone_neg_polarCone`, `dualSol_convexNormalCone_properCone`.
  - `\label{t:feaslins}`: `dualSol_convexNormalCone_submodule`.
  - `\label{t:feasinte}`: `dualSol_convexNormalCone_eq_singleton_zero`,
    `dualSol_convexNormalCone_eq_singleton_zero_of_inter_interior`,
    `dualSol_convexNormalCone_eq_singleton_zero_of_interior_inter`,
    `dualSol_convexNormalCone_eq_singleton_zero_of_zero_mem_interior`.
- Subsection 9.2:
  - Pointwise normal cone and inverse formulas for an affine subspace:
    `span_sub_self_affineSubspace`, `orthogonal_span_sub_self_affineSubspace`,
    `convexNormalCone_affineSubspace_of_mem`, `convexNormalCone_affineSubspace_of_notMem`,
    `mem_convexNormalCone_affineSubspace_iff`, `opInv_convexNormalCone_affineSubspace_of_mem`,
    `opInv_convexNormalCone_affineSubspace_of_notMem`,
    `mem_opInv_convexNormalCone_affineSubspace_iff`.
  - `\label{p:affpara1}`: `primalSol_convexNormalCone_affineSubspace`,
    `primalSol_convexNormalCone_affineSubspace_subset`.
  - `\label{p:affpara2}`: `dualSol_convexNormalCone_affineSubspace`,
    `dualSol_convexNormalCone_affineSubspace_subset`.
  - `\label{p:affpara3}`: `inner_sub_primalSol_adjoint_dualSol_affineSubspace`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_11880

open MonotoneOperator Set Submodule VariationalAnalysis
open scoped InnerProductSpace Pointwise

/-! ### Paramonotonicity and Origin Polarity of Convex Normal Cones -/

section ParamonotoneNormalCone

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The convex normal cone operator $N_C$ of any subset $C \subseteq X$ is paramonotone, since
$N_C = \partial \iota_C$ coincides with the convex subdifferential of its indicator function. -/
theorem isParamonotone_convexNormalCone (C : Set X) :
    IsParamonotone (convexNormalCone C) := by
  rw [← subdifferential_indicatorEReal_eq_convexNormalCone C]
  exact isParamonotone_subdifferential (indicatorEReal C)

/-- When $0 \in S$, the convex normal cone $N_S(0)$ equals the polar cone $S^\ominus$. -/
theorem convexNormalCone_zero_eq_polarCone {S : Set X} (h0 : (0 : X) ∈ S) :
    convexNormalCone S 0 = Metric.polarCone S := by
  ext v
  simp only [mem_convexNormalCone_iff, h0, true_and, sub_zero, Metric.mem_polarCone_iff]

/-- When $0 \in S$, the normal cone at the origin is invariant under taking closure:
$N_S(0) = N_{\overline{S}}(0)$. -/
theorem convexNormalCone_zero_eq_closure {S : Set X} (h0 : (0 : X) ∈ S) :
    convexNormalCone S 0 = convexNormalCone (closure S) 0 := by
  rw [convexNormalCone_zero_eq_polarCone h0,
    convexNormalCone_zero_eq_polarCone (subset_closure h0)]
  ext v
  simp only [Metric.mem_polarCone_iff]
  refine ⟨fun hv w hw ↦ ?_, fun hv w hw ↦ hv w (subset_closure hw)⟩
  have hcl : closure S ⊆ {u : X | ⟪v, u⟫_ℝ ≤ 0} :=
    closure_minimal hv (isClosed_le (continuous_const.inner continuous_id) continuous_const)
  exact hcl hw

/-- At any interior point $x \in \mathrm{int}\,S$, the convex normal cone collapses to $\{0\}$. -/
theorem convexNormalCone_eq_singleton_zero_of_mem_interior {S : Set X} {x : X}
    (hx : x ∈ interior S) : convexNormalCone S x = {0} := by
  ext v
  simp only [mem_convexNormalCone_iff, mem_singleton_iff]
  refine ⟨fun ⟨_, hv⟩ ↦ ?_, fun hv ↦ ⟨interior_subset hx, fun _ _ ↦ by simp [hv]⟩⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  by_contra hv0
  have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let t : ℝ := r / (2 * ‖v‖)
  have ht_pos : 0 < t := div_pos hr (by positivity)
  have hmem : x + t • v ∈ S := by
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht_pos.le]
    have hmul : t * ‖v‖ = r / 2 := by
      dsimp only [t]
      field_simp
    linarith
  have hineq := hv (x + t • v) hmem
  rw [add_sub_cancel_left, real_inner_smul_right] at hineq
  have hvv : ⟪v, v⟫_ℝ ≤ 0 := nonpos_of_mul_nonpos_right hineq ht_pos
  exact hv0 (real_inner_self_nonpos.mp hvv)

end ParamonotoneNormalCone

/-! ### Two Normal Cone Operators and Split Feasibility -/

section NormalConeFeasibility

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- The inner dual cone $U^\oplus = \{x \in X \mid \forall u \in U,\; 0 \le \langle u, x \rangle\}$
equals the negated polar cone $-U^\ominus$. -/
theorem coe_innerDual_eq_neg_polarCone (U : Set X) :
    (ProperCone.innerDual U : Set X) = -Metric.polarCone U := by
  ext x
  rw [SetLike.mem_coe, ProperCone.mem_innerDual, Set.mem_neg, Metric.mem_polarCone_iff]
  refine ⟨fun h w hw ↦ ?_, fun h u hu ↦ ?_⟩
  · rw [inner_neg_left, real_inner_comm, neg_nonpos]
    exact h hw
  · have hw := h u hu
    rw [inner_neg_left, real_inner_comm, neg_nonpos] at hw
    exact hw

/-- For $A = N_U$ and $B = N_V$, the primal solution set is the split feasibility set
$Z = U \cap L^{-1}(V)$. -/
theorem primalSol_convexNormalCone (U : Set X) (L : X →L[ℝ] Y) (V : Set Y) :
    primalSol (convexNormalCone U) L (convexNormalCone V) = U ∩ L ⁻¹' V := by
  ext x
  simp only [mem_primalSol_iff, mem_inter_iff, mem_preimage]
  refine ⟨fun ⟨y, hyV, hxU⟩ ↦ ⟨(mem_convexNormalCone_iff.mp hxU).1,
    (mem_convexNormalCone_iff.mp hyV).1⟩, fun ⟨hxU, hLxV⟩ ↦ ?_⟩
  refine ⟨0, zero_mem_convexNormalCone hLxV, ?_⟩
  simpa using zero_mem_convexNormalCone hxU

/-- For any feasible point $z \in U \cap L^{-1}(V)$, the primal-to-dual traversal fiber of
$(N_U, L, N_V)$ at $z$ equals $N_{V - L(U)}(0)$. -/
theorem traverseK_convexNormalCone {U : Set X} {L : X →L[ℝ] Y} {V : Set Y} {z : X}
    (hz : z ∈ U ∩ L ⁻¹' V) :
    traverseK (convexNormalCone U) L (convexNormalCone V) z =
      convexNormalCone (V - L '' U) 0 := by
  obtain ⟨hzU, hLzV⟩ := hz
  have hLzV' : L z ∈ V := hLzV
  have h0_mem : (0 : Y) ∈ V - L '' U := ⟨L z, hLzV', L z, mem_image_of_mem L hzU, sub_self _⟩
  ext y
  simp only [mem_traverseK_iff, mem_convexNormalCone_iff, hzU, hLzV', true_and, h0_mem, sub_zero]
  constructor
  · rintro ⟨hU, hV⟩ _ ⟨v, hvV, _, ⟨u, huU, rfl⟩, rfl⟩
    have hu := hU u huU
    have hv := hV v hvV
    rw [inner_neg_left, real_inner_comm (u - z) (L.adjoint y),
      ContinuousLinearMap.adjoint_inner_right, map_sub, real_inner_comm y, inner_sub_right,
      neg_nonpos] at hu
    rw [inner_sub_right] at hv
    have hdecomp : v - L u = (v - L z) + (L z - L u) := by abel
    change ⟪y, v - L u⟫_ℝ ≤ 0
    rw [hdecomp, inner_add_right, inner_sub_right (𝕜 := ℝ), inner_sub_right (𝕜 := ℝ)]
    linarith
  · intro h
    refine ⟨fun u huU ↦ ?_, fun v hvV ↦ ?_⟩
    · have hmem : L z - L u ∈ V - L '' U := ⟨L z, hLzV', L u, mem_image_of_mem L huU, rfl⟩
      have hineq := h (L z - L u) hmem
      rw [inner_neg_left, real_inner_comm (u - z) (L.adjoint y),
        ContinuousLinearMap.adjoint_inner_right, map_sub, real_inner_comm y]
      rw [inner_sub_right] at hineq ⊢
      linarith
    · have hmem : v - L z ∈ V - L '' U := ⟨v, hvV, L z, mem_image_of_mem L hzU, rfl⟩
      exact h (v - L z) hmem

/-- When $U \cap L^{-1}(V) \neq \varnothing$, the dual solution set for $(N_U, L, N_V)$ satisfies
$K = N_{V - L(U)}(0) = N_{\overline{V - L(U)}}(0)$. -/
theorem dualSol_convexNormalCone {U : Set X} {L : X →L[ℝ] Y} {V : Set Y}
    (hUV : (U ∩ L ⁻¹' V).Nonempty) :
    dualSol (convexNormalCone U) L (convexNormalCone V) = convexNormalCone (V - L '' U) 0 ∧
      convexNormalCone (V - L '' U) 0 = convexNormalCone (closure (V - L '' U)) 0 := by
  obtain ⟨z, hz⟩ := hUV
  have hz_sol : z ∈ primalSol (convexNormalCone U) L (convexNormalCone V) := by
    rwa [primalSol_convexNormalCone]
  have h0_mem : (0 : Y) ∈ V - L '' U :=
    ⟨L z, hz.2, L z, mem_image_of_mem L hz.1, sub_self _⟩
  refine ⟨?_, convexNormalCone_zero_eq_closure h0_mem⟩
  rw [← traverseK_eq_dualSol (isParamonotone_convexNormalCone U)
    (isParamonotone_convexNormalCone V) hz_sol, traverseK_convexNormalCone hz]

/-- Closure form $K = N_{\overline{V - L(U)}}(0)$ of the dual solution set when
$U \cap L^{-1}(V) \neq \varnothing$. -/
theorem dualSol_convexNormalCone_eq_closure {U : Set X} {L : X →L[ℝ] Y} {V : Set Y}
    (hUV : (U ∩ L ⁻¹' V).Nonempty) :
    dualSol (convexNormalCone U) L (convexNormalCone V) =
      convexNormalCone (closure (V - L '' U)) 0 := by
  obtain ⟨h₁, h₂⟩ := dualSol_convexNormalCone hUV
  exact h₁.trans h₂

/-- In the Douglas–Rachford setting ($Y = X$ and $L = \mathrm{Id}$) with
$U \cap V \neq \varnothing$, the dual solution set is $K = N_{V - U}(0)$. -/
theorem dualSol_convexNormalCone_id {U V : Set X} (hUV : (U ∩ V).Nonempty) :
    dualSol (convexNormalCone U) (.id ℝ X) (convexNormalCone V) =
      convexNormalCone (V - U) 0 := by
  have h := (dualSol_convexNormalCone (L := .id ℝ X) hUV).1
  simpa using h

/-- When $U$ and $V$ are cones with $U \cap L^{-1}(V) \neq \varnothing$, the dual solution set of
$(N_U, L, N_V)$ equals $V^\ominus \cap L^{-*}(U^\oplus)$. -/
theorem dualSol_convexNormalCone_of_cone {U : Set X} {L : X →L[ℝ] Y} {V : Set Y}
    (hUV : (U ∩ L ⁻¹' V).Nonempty)
    (hU : ∀ u ∈ U, ∀ c : ℝ, 0 < c → c • u ∈ U)
    (hV : ∀ v ∈ V, ∀ c : ℝ, 0 < c → c • v ∈ V) :
    dualSol (convexNormalCone U) L (convexNormalCone V) =
      Metric.polarCone V ∩ L.adjoint ⁻¹' (ProperCone.innerDual U : Set X) := by
  obtain ⟨z, hzU, hLzV⟩ := hUV
  have h0_mem : (0 : Y) ∈ V - L '' U := ⟨L z, hLzV, L z, mem_image_of_mem L hzU, sub_self _⟩
  rw [(dualSol_convexNormalCone ⟨z, hzU, hLzV⟩).1, convexNormalCone_zero_eq_polarCone h0_mem]
  ext y
  simp only [Metric.mem_polarCone_iff, mem_inter_iff, mem_preimage, SetLike.mem_coe,
    ProperCone.mem_innerDual]
  constructor
  · intro hy
    refine ⟨fun v hvV ↦ ?_, fun u huU ↦ ?_⟩
    · by_contra hpos
      push Not at hpos
      let c : ℝ := (max ⟪y, L z⟫_ℝ 0 + 1) / ⟪y, v⟫_ℝ
      have hc : 0 < c := div_pos (by positivity) hpos
      have hmem : c • v - L z ∈ V - L '' U :=
        ⟨c • v, hV v hvV c hc, L z, mem_image_of_mem L hzU, rfl⟩
      have hineq := hy (c • v - L z) hmem
      rw [inner_sub_right, real_inner_smul_right] at hineq
      have hmul : c * ⟪y, v⟫_ℝ = max ⟪y, L z⟫_ℝ 0 + 1 := div_mul_cancel₀ _ hpos.ne'
      have hle : ⟪y, L z⟫_ℝ ≤ max ⟪y, L z⟫_ℝ 0 := le_max_left _ _
      linarith
    · rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
      by_contra hneg
      push Not at hneg
      have hpos : 0 < -⟪y, L u⟫_ℝ := neg_pos.mpr hneg
      let c : ℝ := (max (-⟪y, L z⟫_ℝ) 0 + 1) / (-⟪y, L u⟫_ℝ)
      have hc : 0 < c := div_pos (by positivity) hpos
      have hmem : L z - L (c • u) ∈ V - L '' U :=
        ⟨L z, hLzV, L (c • u), mem_image_of_mem L (hU u huU c hc), rfl⟩
      have hineq := hy (L z - L (c • u)) hmem
      rw [map_smul, inner_sub_right, real_inner_smul_right] at hineq
      have hmul : c * (-⟪y, L u⟫_ℝ) = max (-⟪y, L z⟫_ℝ) 0 + 1 := div_mul_cancel₀ _ hpos.ne'
      have hle : -⟪y, L z⟫_ℝ ≤ max (-⟪y, L z⟫_ℝ) 0 := le_max_left _ _
      linarith
  · rintro ⟨hyV, hyU⟩ _ ⟨v, hvV, _, ⟨u, huU, rfl⟩, rfl⟩
    have hv := hyV v hvV
    have hu := hyU huU
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm] at hu
    rw [inner_sub_right]
    linarith

/-- Equivalent polar-cone form $K = V^\ominus \cap L^{-*}(-U^\ominus)$ when $U$ and $V$ are cones
with $U \cap L^{-1}(V) \neq \varnothing$. -/
theorem dualSol_convexNormalCone_of_cone_neg_polarCone {U : Set X} {L : X →L[ℝ] Y} {V : Set Y}
    (hUV : (U ∩ L ⁻¹' V).Nonempty)
    (hU : ∀ u ∈ U, ∀ c : ℝ, 0 < c → c • u ∈ U)
    (hV : ∀ v ∈ V, ∀ c : ℝ, 0 < c → c • v ∈ V) :
    dualSol (convexNormalCone U) L (convexNormalCone V) =
      Metric.polarCone V ∩ L.adjoint ⁻¹' (-Metric.polarCone U) := by
  rw [dualSol_convexNormalCone_of_cone hUV hU hV, coe_innerDual_eq_neg_polarCone]

/-- Specialization of conic EFPR duality to bundled proper cones `U : ProperCone ℝ X` and
`V : ProperCone ℝ Y`, where $0 \in U \cap L^{-1}(V)$ holds automatically. -/
theorem dualSol_convexNormalCone_properCone (U : ProperCone ℝ X) (L : X →L[ℝ] Y)
    (V : ProperCone ℝ Y) :
    dualSol (convexNormalCone (U : Set X)) L (convexNormalCone (V : Set Y)) =
      Metric.polarCone (V : Set Y) ∩ L.adjoint ⁻¹' (ProperCone.innerDual (U : Set X) : Set X) := by
  refine dualSol_convexNormalCone_of_cone ⟨0, zero_mem U, by simp [zero_mem V]⟩
    (fun u hu c hc ↦ ?_) (fun v hv c hc ↦ ?_)
  · exact Submodule.smul_mem U.toSubmodule (⟨c, hc.le⟩ : NNReal) hu
  · exact Submodule.smul_mem V.toSubmodule (⟨c, hc.le⟩ : NNReal) hv

/-- For linear subspaces $U \subseteq X$ and $V \subseteq Y$, the dual solution set of
$(N_U, L, N_V)$ equals $V^\perp \cap L^{-*}(U^\perp)$. -/
theorem dualSol_convexNormalCone_submodule (U : Submodule ℝ X) (L : X →L[ℝ] Y)
    (V : Submodule ℝ Y) :
    dualSol (convexNormalCone (U : Set X)) L (convexNormalCone (V : Set Y)) =
      (Vᗮ : Set Y) ∩ L.adjoint ⁻¹' (Uᗮ : Set X) := by
  rw [dualSol_convexNormalCone_of_cone_neg_polarCone ⟨0, U.zero_mem, by simp [V.zero_mem]⟩
    (fun u hu c _ ↦ U.smul_mem c hu) (fun v hv c _ ↦ V.smul_mem c hv),
    Metric.polarCone_submodule, Metric.polarCone_submodule]
  have hneg : -(Uᗮ : Set X) = (Uᗮ : Set X) := by
    ext x
    rw [Set.mem_neg, SetLike.mem_coe, SetLike.mem_coe, Submodule.neg_mem_iff]
  rw [hneg]

end NormalConeFeasibility

section InteriorSubHelpers

variable {Y : Type*} [NormedAddCommGroup Y]

private lemma zero_mem_interior_closure_of_inter_interior {V T : Set Y}
    (h : (V ∩ interior T).Nonempty) :
    (0 : Y) ∈ interior (closure (V - T)) := by
  obtain ⟨w₀, hwV, hwInt⟩ := h
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior w₀ hwInt
  exact interior_maximal (fun y hy ↦ subset_closure <| by
    rw [Metric.mem_ball, dist_zero_right] at hy
    have hmem : w₀ - y ∈ T := interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
      exact hy
    exact ⟨w₀, hwV, w₀ - y, hmem, sub_sub_cancel w₀ y⟩) Metric.isOpen_ball
    (Metric.mem_ball_self hr)

private lemma zero_mem_interior_closure_of_interior_inter {V T : Set Y}
    (h : (interior V ∩ T).Nonempty) :
    (0 : Y) ∈ interior (closure (V - T)) := by
  obtain ⟨w₀, hwInt, hwT⟩ := h
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior w₀ hwInt
  exact interior_maximal (fun y hy ↦ subset_closure <| by
    rw [Metric.mem_ball, dist_zero_right] at hy
    have hmem : w₀ + y ∈ V := interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hy
    exact ⟨w₀ + y, hmem, w₀, hwT, add_sub_cancel_left w₀ y⟩) Metric.isOpen_ball
    (Metric.mem_ball_self hr)

end InteriorSubHelpers

section NormalConeFeasibilityInterior

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Under $U \cap L^{-1}(V) \neq \varnothing$, if any of the interior qualification conditions
$V \cap \mathrm{int}(L(U)) \neq \varnothing$, $\mathrm{int}(V) \cap L(U) \neq \varnothing$, or
$0 \in \mathrm{int}(\overline{V - L(U)})$ holds, then the dual solution set collapses to $\{0\}$.
-/
theorem dualSol_convexNormalCone_eq_singleton_zero {U : Set X} {L : X →L[ℝ] Y} {V : Set Y}
    (hUV : (U ∩ L ⁻¹' V).Nonempty)
    (hint : (V ∩ interior (L '' U)).Nonempty ∨ (interior V ∩ L '' U).Nonempty ∨
      (0 : Y) ∈ interior (closure (V - L '' U))) :
    dualSol (convexNormalCone U) L (convexNormalCone V) = {0} := by
  rw [dualSol_convexNormalCone_eq_closure hUV]
  have h0 : (0 : Y) ∈ interior (closure (V - L '' U)) := by
    rcases hint with h₁ | h₂ | h₃
    · exact zero_mem_interior_closure_of_inter_interior h₁
    · exact zero_mem_interior_closure_of_interior_inter h₂
    · exact h₃
  exact convexNormalCone_eq_singleton_zero_of_mem_interior h0

/-- If $V \cap \mathrm{int}(L(U)) \neq \varnothing$, then $(N_U, L, N_V)$ has unique dual solution
$K = \{0\}$. -/
theorem dualSol_convexNormalCone_eq_singleton_zero_of_inter_interior {U : Set X} {L : X →L[ℝ] Y}
    {V : Set Y} (h : (V ∩ interior (L '' U)).Nonempty) :
    dualSol (convexNormalCone U) L (convexNormalCone V) = {0} := by
  obtain ⟨w, hwV, hwInt⟩ := h
  obtain ⟨u, huU, hLu⟩ := interior_subset hwInt
  exact dualSol_convexNormalCone_eq_singleton_zero
    ⟨u, huU, mem_preimage.mpr (hLu.symm ▸ hwV)⟩ (Or.inl ⟨w, hwV, hwInt⟩)

/-- If $\mathrm{int}(V) \cap L(U) \neq \varnothing$, then $(N_U, L, N_V)$ has unique dual solution
$K = \{0\}$. -/
theorem dualSol_convexNormalCone_eq_singleton_zero_of_interior_inter {U : Set X} {L : X →L[ℝ] Y}
    {V : Set Y} (h : (interior V ∩ L '' U).Nonempty) :
    dualSol (convexNormalCone U) L (convexNormalCone V) = {0} := by
  obtain ⟨w, hwInt, u, huU, hLu⟩ := h
  exact dualSol_convexNormalCone_eq_singleton_zero
    ⟨u, huU, mem_preimage.mpr (hLu.symm ▸ interior_subset hwInt)⟩
    (Or.inr (Or.inl ⟨w, hwInt, u, huU, hLu⟩))

/-- If $U \cap L^{-1}(V) \neq \varnothing$ and $0 \in \mathrm{int}(\overline{V - L(U)})$, then
$(N_U, L, N_V)$ has unique dual solution $K = \{0\}$. -/
theorem dualSol_convexNormalCone_eq_singleton_zero_of_zero_mem_interior {U : Set X}
    {L : X →L[ℝ] Y} {V : Set Y} (hUV : (U ∩ L ⁻¹' V).Nonempty)
    (h : (0 : Y) ∈ interior (closure (V - L '' U))) :
    dualSol (convexNormalCone U) L (convexNormalCone V) = {0} :=
  dualSol_convexNormalCone_eq_singleton_zero hUV (Or.inr (Or.inr h))

end NormalConeFeasibilityInterior

/-! ### Normal Cone Operator of an Affine Subspace -/

section AffineNormalConeBasic

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- For every affine subspace $U \subseteq X$ (including the empty affine subspace $\bot$), the
linear span of $U - U$ equals its direction submodule `U.direction`. -/
theorem span_sub_self_affineSubspace (U : AffineSubspace ℝ X) :
    span ℝ ((U : Set X) - (U : Set X)) = U.direction := by
  rcases (U : Set X).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
  · have hbot : U = ⊥ := (AffineSubspace.coe_eq_bot_iff U).mp hemp
    subst hbot
    simp
  · have hdiff : (U : Set X) - (U : Set X) = (U.direction : Set X) := by
      ext w
      simp only [mem_sub, SetLike.mem_coe]
      refine ⟨fun ⟨u₁, hu₁, u₂, hu₂, hsub⟩ ↦ ?_, fun hw ↦ ?_⟩
      · rw [← hsub, ← vsub_eq_sub]
        exact AffineSubspace.vsub_mem_direction hu₁ hu₂
      · refine ⟨w +ᵥ x₀, AffineSubspace.vadd_mem_of_mem_direction hw hx₀, x₀, hx₀, ?_⟩
        simp [vadd_eq_add]
    rw [hdiff, Submodule.span_eq]

/-- For every affine subspace $U \subseteq X$, the orthogonal complement of $\mathrm{span}(U - U)$
equals `U.directionᗮ`. -/
@[simp, grind =]
theorem orthogonal_span_sub_self_affineSubspace (U : AffineSubspace ℝ X) :
    (span ℝ ((U : Set X) - (U : Set X)))ᗮ = U.directionᗮ := by
  rw [span_sub_self_affineSubspace]

/-- At any point $x \in U$ of an affine subspace $U \subseteq X$, the convex normal cone $N_U(x)$
equals `(U.directionᗮ : Set X)`. -/
theorem convexNormalCone_affineSubspace_of_mem {U : AffineSubspace ℝ X} {x : X} (hx : x ∈ U) :
    convexNormalCone (U : Set X) x = (U.directionᗮ : Set X) := by
  ext v
  simp only [mem_convexNormalCone_iff, SetLike.mem_coe, hx, true_and, Submodule.mem_orthogonal]
  constructor
  · intro hv w hw
    have h₁ := hv (w +ᵥ x) (AffineSubspace.vadd_mem_of_mem_direction hw hx)
    have h₂ := hv ((-w) +ᵥ x) (AffineSubspace.vadd_mem_of_mem_direction (U.direction.neg_mem hw) hx)
    simp only [vadd_eq_add, add_sub_cancel_right, inner_neg_right] at h₁ h₂
    rw [real_inner_comm]
    linarith
  · intro hv y hy
    have hdir : y - x ∈ U.direction := by
      rw [← vsub_eq_sub]
      exact AffineSubspace.vsub_mem_direction hy hx
    rw [real_inner_comm, hv (y - x) hdir]

/-- Outside an affine subspace $U \subseteq X$, the convex normal cone $N_U(x)$ is empty. -/
theorem convexNormalCone_affineSubspace_of_notMem {U : AffineSubspace ℝ X} {x : X} (hx : x ∉ U) :
    convexNormalCone (U : Set X) x = ∅ :=
  convexNormalCone_of_notMem hx

/-- Pointwise membership in $N_U(x)$ for an affine subspace $U \subseteq X$:
$v \in N_U(x) \iff x \in U \land v \in U.\mathrm{direction}^\perp$. -/
@[grind =]
theorem mem_convexNormalCone_affineSubspace_iff {U : AffineSubspace ℝ X} {x v : X} :
    v ∈ convexNormalCone (U : Set X) x ↔ x ∈ U ∧ v ∈ U.directionᗮ := by
  by_cases hx : x ∈ U
  · rw [convexNormalCone_affineSubspace_of_mem hx]
    simp [hx]
  · rw [convexNormalCone_affineSubspace_of_notMem hx]
    simp [hx]

/-- Pointwise membership in $N_U^{-1}(u)$ for an affine subspace $U \subseteq X$:
$x \in N_U^{-1}(u) \iff u \in U.\mathrm{direction}^\perp \land x \in U$. -/
@[grind =]
theorem mem_opInv_convexNormalCone_affineSubspace_iff {U : AffineSubspace ℝ X} {u x : X} :
    x ∈ opInv (convexNormalCone (U : Set X)) u ↔ u ∈ U.directionᗮ ∧ x ∈ U := by
  rw [mem_opInv_iff, mem_convexNormalCone_affineSubspace_iff, and_comm]

/-- For $u \in U.\mathrm{direction}^\perp$, the inverse normal cone $N_U^{-1}(u)$ equals $U$. -/
theorem opInv_convexNormalCone_affineSubspace_of_mem {U : AffineSubspace ℝ X} {u : X}
    (hu : u ∈ U.directionᗮ) :
    opInv (convexNormalCone (U : Set X)) u = (U : Set X) := by
  ext x
  rw [mem_opInv_convexNormalCone_affineSubspace_iff]
  simp [hu]

/-- For $u \notin U.\mathrm{direction}^\perp$, the inverse normal cone $N_U^{-1}(u)$ is empty. -/
theorem opInv_convexNormalCone_affineSubspace_of_notMem {U : AffineSubspace ℝ X} {u : X}
    (hu : u ∉ U.directionᗮ) :
    opInv (convexNormalCone (U : Set X)) u = ∅ := by
  ext x
  rw [mem_opInv_convexNormalCone_affineSubspace_iff]
  simp [hu]

end AffineNormalConeBasic

section AffineSubspaceDuality

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- For an affine subspace $U \subseteq X$ and $A = N_U$, the primal solution set satisfies
$Z = U \cap L^{-1}(B^{-1}(L^{-*}(U.\mathrm{direction}^\perp))) =
U \cap (L^* B L)^{-1}(U.\mathrm{direction}^\perp)$. -/
theorem primalSol_convexNormalCone_affineSubspace (U : AffineSubspace ℝ X) (L : X →L[ℝ] Y)
    (B : Y → Set Y) :
    primalSol (convexNormalCone (U : Set X)) L B =
        (U : Set X) ∩ {x | ∃ y ∈ L.adjoint ⁻¹' (U.directionᗮ : Set X), L x ∈ opInv B y} ∧
      (U : Set X) ∩ {x | ∃ y ∈ L.adjoint ⁻¹' (U.directionᗮ : Set X), L x ∈ opInv B y} =
        (U : Set X) ∩ {x | ∃ w ∈ (U.directionᗮ : Set X), w ∈ L.adjoint '' B (L x)} := by
  refine ⟨?_, ?_⟩
  · ext x
    simp only [mem_primalSol_iff, mem_convexNormalCone_affineSubspace_iff, Submodule.neg_mem_iff,
      mem_inter_iff, SetLike.mem_coe, Set.mem_ofPred_eq, mem_preimage, mem_opInv_iff]
    exact ⟨fun ⟨y, hyB, hxU, hLy⟩ ↦ ⟨hxU, y, hLy, hyB⟩,
      fun ⟨hxU, y, hLy, hyB⟩ ↦ ⟨y, hyB, hxU, hLy⟩⟩
  · ext x
    simp only [mem_inter_iff, SetLike.mem_coe, Set.mem_ofPred_eq, mem_preimage, mem_opInv_iff,
      mem_image]
    refine and_congr_right fun _ ↦ ⟨fun ⟨y, hLy, hyB⟩ ↦ ⟨L.adjoint y, hLy, y, hyB, rfl⟩,
      fun ⟨_, hw, y, hyB, hLy⟩ ↦ ⟨y, hLy ▸ hw, hyB⟩⟩

/-- For an affine subspace $U \subseteq X$ and $A = N_U$, every primal solution lies in $U$. -/
theorem primalSol_convexNormalCone_affineSubspace_subset (U : AffineSubspace ℝ X) (L : X →L[ℝ] Y)
    (B : Y → Set Y) :
    primalSol (convexNormalCone (U : Set X)) L B ⊆ (U : Set X) := by
  rw [(primalSol_convexNormalCone_affineSubspace U L B).1]
  exact inter_subset_left

/-- For an affine subspace $U \subseteq X$ and $A = N_U$, every dual solution lies in
$L^{-*}(U.\mathrm{direction}^\perp)$. -/
theorem dualSol_convexNormalCone_affineSubspace_subset (U : AffineSubspace ℝ X) (L : X →L[ℝ] Y)
    (B : Y → Set Y) :
    dualSol (convexNormalCone (U : Set X)) L B ⊆
      L.adjoint ⁻¹' (U.directionᗮ : Set X) := by
  intro y hy
  obtain ⟨x, hxA, _⟩ := mem_dualSol_iff.mp hy
  rw [mem_convexNormalCone_affineSubspace_iff, Submodule.neg_mem_iff] at hxA
  exact hxA.2

/-- When $U \subseteq X$ is an affine subspace and $B$ is paramonotone, for every primal solution
$z \in Z$, the dual solution set of $(N_U, L, B)$ equals
$K = L^{-*}(U.\mathrm{direction}^\perp) \cap B(L z)$. -/
theorem dualSol_convexNormalCone_affineSubspace {U : AffineSubspace ℝ X} {L : X →L[ℝ] Y}
    {B : Y → Set Y} (hB : IsParamonotone B) {z : X}
    (hz : z ∈ primalSol (convexNormalCone (U : Set X)) L B) :
    dualSol (convexNormalCone (U : Set X)) L B =
      L.adjoint ⁻¹' (U.directionᗮ : Set X) ∩ B (L z) := by
  have hzU : z ∈ U := primalSol_convexNormalCone_affineSubspace_subset U L B hz
  rw [← traverseK_eq_dualSol (isParamonotone_convexNormalCone (U : Set X)) hB hz]
  ext y
  simp only [mem_traverseK_iff, mem_convexNormalCone_affineSubspace_iff, hzU, true_and,
    Submodule.neg_mem_iff, mem_inter_iff, mem_preimage, SetLike.mem_coe]

/-- For an affine subspace $U \subseteq X$ and $A = N_U$, primal differences are orthogonal to
adjoint images of dual solutions: $Z - Z \perp L^*(K)$. -/
theorem inner_sub_primalSol_adjoint_dualSol_affineSubspace {U : AffineSubspace ℝ X}
    {L : X →L[ℝ] Y} {B : Y → Set Y} {w v : X}
    (hw : w ∈ primalSol (convexNormalCone (U : Set X)) L B -
      primalSol (convexNormalCone (U : Set X)) L B)
    (hv : v ∈ L.adjoint '' dualSol (convexNormalCone (U : Set X)) L B) :
    ⟪w, v⟫_ℝ = 0 := by
  obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := mem_sub.mp hw
  obtain ⟨k, hk, rfl⟩ := hv
  have hz₁U : z₁ ∈ U := primalSol_convexNormalCone_affineSubspace_subset U L B hz₁
  have hz₂U : z₂ ∈ U := primalSol_convexNormalCone_affineSubspace_subset U L B hz₂
  have hw_dir : z₁ - z₂ ∈ U.direction := by
    rw [← vsub_eq_sub]
    exact AffineSubspace.vsub_mem_direction hz₁U hz₂U
  have hk_orth : L.adjoint k ∈ U.directionᗮ :=
    dualSol_convexNormalCone_affineSubspace_subset U L B hk
  exact (Submodule.mem_orthogonal U.direction (L.adjoint k)).mp hk_orth (z₁ - z₂) hw_dir

end AffineSubspaceDuality

/-! ### Planar Non-Vacuity Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section PlanarBenchmarks

/-- Planar reflection-across-the-second-axis continuous linear map $(x_0, x_1) \mapsto (-x_0, x_1)$
on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarConeFlipCLM :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  .id ℝ (EuclideanSpace ℝ (Fin 2)) -
    (2 : ℝ) • ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).smulRight
      (WithLp.toLp 2 ![1, 0]))

theorem planarConeFlipCLM_def :
    planarConeFlipCLM =
      .id ℝ (EuclideanSpace ℝ (Fin 2)) -
        (2 : ℝ) • ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).smulRight
          (WithLp.toLp 2 ![1, 0])) := rfl

@[simp, grind =]
theorem planarConeFlipCLM_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    (planarConeFlipCLM x).ofLp 0 = -x.ofLp 0 := by
  rw [planarConeFlipCLM_def]
  simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, PiLp.sub_apply, PiLp.smul_apply,
    Matrix.cons_val_zero, smul_eq_mul, mul_one]
  change x.ofLp 0 - 2 * x.ofLp 0 = -x.ofLp 0
  ring

@[simp, grind =]
theorem planarConeFlipCLM_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    (planarConeFlipCLM x).ofLp 1 = x.ofLp 1 := by
  rw [planarConeFlipCLM_def]
  simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, PiLp.sub_apply, PiLp.smul_apply,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, mul_zero, sub_zero]

@[simp, grind =]
theorem adjoint_planarConeFlipCLM : planarConeFlipCLM.adjoint = planarConeFlipCLM := by
  refine ((ContinuousLinearMap.eq_adjoint_iff planarConeFlipCLM planarConeFlipCLM).mpr
    fun x y ↦ ?_).symm
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [planarConeFlipCLM_apply_zero, planarConeFlipCLM_apply_one, RCLike.inner_apply,
    conj_trivial]
  ring

/-- Concrete primal cone-feasibility benchmark on $\mathbb{R}^2$: for $U = V = \mathbb{R}_+^2$ and
$L(x_0, x_1) = (-x_0, x_1)$, the primal solution set is the nontrivial vertical half-axis
$\{(0, x_1) \mid 0 \le x_1\}$. -/
theorem primalSol_nonnegOrthant_flip :
    primalSol (convexNormalCone (ProperCone.nonnegOrthant (Fin 2) : Set (EuclideanSpace ℝ (Fin 2))))
      planarConeFlipCLM
      (convexNormalCone (ProperCone.nonnegOrthant (Fin 2) : Set (EuclideanSpace ℝ (Fin 2)))) =
      {x : EuclideanSpace ℝ (Fin 2) | x.ofLp 0 = 0 ∧ 0 ≤ x.ofLp 1} := by
  rw [primalSol_convexNormalCone]
  ext x
  simp only [mem_inter_iff, SetLike.mem_coe, ProperCone.mem_nonnegOrthant_iff, mem_preimage,
    Fin.forall_fin_two, planarConeFlipCLM_apply_zero, planarConeFlipCLM_apply_one,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hx0, hx1⟩, ⟨hnx0, _⟩⟩
    exact ⟨by linarith, hx1⟩
  · rintro ⟨hx0, hx1⟩
    exact ⟨⟨by linarith, hx1⟩, ⟨by linarith, hx1⟩⟩

/-- Concrete boundary dual cone-feasibility benchmark on $\mathbb{R}^2$: when Slater interior
qualification fails for $U = V = \mathbb{R}_+^2$ and $L(x_0, x_1) = (-x_0, x_1)$, the dual solution
set is the nontrivial horizontal nonpositive half-axis $\{(y_0, 0) \mid y_0 \le 0\} \neq \{0\}$. -/
theorem dualSol_nonnegOrthant_flip :
    dualSol (convexNormalCone (ProperCone.nonnegOrthant (Fin 2) : Set (EuclideanSpace ℝ (Fin 2))))
      planarConeFlipCLM
      (convexNormalCone (ProperCone.nonnegOrthant (Fin 2) : Set (EuclideanSpace ℝ (Fin 2)))) =
      {y : EuclideanSpace ℝ (Fin 2) | y.ofLp 0 ≤ 0 ∧ y.ofLp 1 = 0} := by
  rw [dualSol_convexNormalCone_properCone,
    (ProperCone.isSelfDual_nonnegOrthant (Fin 2)).innerDual_eq, adjoint_planarConeFlipCLM]
  ext y
  simp only [mem_inter_iff, Metric.mem_polarCone_iff, SetLike.mem_coe,
    ProperCone.mem_nonnegOrthant_iff, mem_preimage, Fin.forall_fin_two,
    planarConeFlipCLM_apply_zero, planarConeFlipCLM_apply_one, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hpol, hny0, hy1⟩
    have hy0 : y.ofLp 0 ≤ 0 := by linarith
    have he1 := hpol (WithLp.toLp 2 ![0, 1]) ⟨by simp, by simp⟩
    rw [PiLp.inner_apply, Fin.sum_univ_two] at he1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      RCLike.inner_apply, conj_trivial] at he1
    exact ⟨hy0, by linarith⟩
  · rintro ⟨hy0, hy1⟩
    refine ⟨fun v ⟨hv0, _⟩ ↦ ?_, ⟨by linarith, by linarith⟩⟩
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, hy1, mul_zero, add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hv0 hy0

/-- Concrete Slater interior qualification benchmark on $\mathbb{R}^2$: for $U = V = \mathbb{R}_+^2$
and $L = \mathrm{Id}$, the interior point $(1, 1) \in \mathrm{int}(\mathbb{R}_+^2) \cap
\mathrm{Id}(\mathbb{R}_+^2)$ collapses the dual solution set to $\{0\}$. -/
theorem dualSol_nonnegOrthant_id :
    dualSol (convexNormalCone (ProperCone.nonnegOrthant (Fin 2) : Set (EuclideanSpace ℝ (Fin 2))))
      (.id ℝ (EuclideanSpace ℝ (Fin 2)))
      (convexNormalCone (ProperCone.nonnegOrthant (Fin 2) : Set (EuclideanSpace ℝ (Fin 2)))) =
      {0} := by
  apply dualSol_convexNormalCone_eq_singleton_zero_of_interior_inter
  refine ⟨WithLp.toLp 2 ![1, 1], ?_, WithLp.toLp 2 ![1, 1], ?_, rfl⟩
  · rw [ProperCone.mem_interior_nonnegOrthant_iff, Fin.forall_fin_two]
    simp
  · rw [SetLike.mem_coe, ProperCone.mem_nonnegOrthant_iff, Fin.forall_fin_two]
    simp

/-- The horizontal affine line $\{(t, 1) \mid t \in \mathbb{R}\}$ in `EuclideanSpace ℝ (Fin 2)`,
a non-linear affine subspace ($0 \notin U$). -/
noncomputable def planarHorizontalLine : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  AffineSubspace.mk' (WithLp.toLp 2 ![0, 1])
    (ℝ ∙ (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)))

theorem planarHorizontalLine_def :
    planarHorizontalLine =
      AffineSubspace.mk' (WithLp.toLp 2 ![0, 1])
        (ℝ ∙ (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))) := rfl

@[simp, grind =]
theorem direction_planarHorizontalLine :
    planarHorizontalLine.direction =
      (ℝ ∙ (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))) :=
  AffineSubspace.direction_mk' _ _

@[simp, grind =]
theorem mem_planarHorizontalLine_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ planarHorizontalLine ↔ x.ofLp 1 = 1 := by
  rw [planarHorizontalLine_def, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hc
    simp only [PiLp.smul_apply, PiLp.sub_apply, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul, mul_zero] at h1
    linarith
  · intro hx1
    refine ⟨x.ofLp 0, ?_⟩
    ext i
    fin_cases i
    · simp
    · simp [hx1]

/-- Coordinate projection $(x_0, x_1) \mapsto (0, x_1)$ onto the second axis in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarCoordProj1 :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).smulRight (WithLp.toLp 2 ![0, 1])

theorem planarCoordProj1_def :
    planarCoordProj1 =
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).smulRight (WithLp.toLp 2 ![0, 1]) := rfl

@[simp, grind =]
theorem planarCoordProj1_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    (planarCoordProj1 x).ofLp 0 = 0 := by
  rw [planarCoordProj1_def]
  simp only [ContinuousLinearMap.smulRight_apply, PiLp.smul_apply,
    Matrix.cons_val_zero, smul_eq_mul, mul_zero]

@[simp, grind =]
theorem planarCoordProj1_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    (planarCoordProj1 x).ofLp 1 = x.ofLp 1 := by
  rw [planarCoordProj1_def]
  simp only [ContinuousLinearMap.smulRight_apply, PiLp.smul_apply,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, mul_one]
  rfl

@[simp, grind =]
theorem adjoint_planarCoordProj1 : planarCoordProj1.adjoint = planarCoordProj1 := by
  refine ((ContinuousLinearMap.eq_adjoint_iff planarCoordProj1 planarCoordProj1).mpr
    fun x y ↦ ?_).symm
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [planarCoordProj1_apply_zero, planarCoordProj1_apply_one, RCLike.inner_apply,
    conj_trivial]
  ring

private lemma mem_orthogonal_direction_planarHorizontalLine_iff {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ planarHorizontalLine.directionᗮ ↔ v.ofLp 0 = 0 := by
  rw [direction_planarHorizontalLine, Submodule.mem_orthogonal_singleton_iff_inner_left,
    PiLp.inner_apply, Fin.sum_univ_two]
  simp

/-- Concrete primal affine-subspace benchmark on $\mathbb{R}^2$: for the shifted line
$U = \{(t, 1) \mid t \in \mathbb{R}\}$, $L(x_0, x_1) = (0, x_1)$, and $B = \mathrm{Id}$, the
primal solution set equals $U$ itself. -/
theorem primalSol_planarHorizontalLine :
    primalSol (convexNormalCone (planarHorizontalLine : Set (EuclideanSpace ℝ (Fin 2))))
      planarCoordProj1 (ofFun (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))) =
      (planarHorizontalLine : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [(primalSol_convexNormalCone_affineSubspace planarHorizontalLine planarCoordProj1
    (ofFun id)).1]
  ext x
  simp only [mem_inter_iff, SetLike.mem_coe, Set.mem_ofPred_eq, mem_preimage,
    adjoint_planarCoordProj1, mem_orthogonal_direction_planarHorizontalLine_iff, mem_opInv_iff,
    mem_ofFun_iff, id_eq]
  refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, planarCoordProj1 x, ?_, rfl⟩⟩
  simp

/-- Concrete dual affine-subspace benchmark on $\mathbb{R}^2$: for $U = \{(t, 1) \mid t \in
\mathbb{R}\}$, $L(x_0, x_1) = (0, x_1)$, and paramonotone $B = \mathrm{Id}$, evaluating at the
primal solution $(0, 1) \in Z$ yields $K = \{(0, 1)\}$. -/
theorem dualSol_planarHorizontalLine :
    dualSol (convexNormalCone (planarHorizontalLine : Set (EuclideanSpace ℝ (Fin 2))))
      planarCoordProj1 (ofFun (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))) =
      {WithLp.toLp 2 ![0, 1]} := by
  have hz : WithLp.toLp 2 ![0, 1] ∈
      primalSol (convexNormalCone (planarHorizontalLine : Set (EuclideanSpace ℝ (Fin 2))))
        planarCoordProj1 (ofFun (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))) := by
    rw [primalSol_planarHorizontalLine, SetLike.mem_coe, mem_planarHorizontalLine_iff]
    simp
  rw [dualSol_convexNormalCone_affineSubspace isParamonotone_ofFun_id hz]
  ext y
  simp only [mem_inter_iff, mem_preimage, adjoint_planarCoordProj1, SetLike.mem_coe,
    mem_orthogonal_direction_planarHorizontalLine_iff, planarCoordProj1_apply_zero, true_and,
    mem_ofFun_iff, id_eq, mem_singleton_iff]
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · rw [hy]
    ext i
    fin_cases i <;> simp
  · rw [hy]
    ext i
    fin_cases i <;> simp

/-- Non-vacuous orthogonality witness on $\mathbb{R}^2$: $0 \notin U$, $Z - Z$ contains the nonzero
vector $e_0 = (1, 0)$, $L^*(K)$ contains the nonzero vector $e_1 = (0, 1)$, and their inner product
vanishes. -/
theorem planarHorizontalLine_orthogonality_witness :
    (0 : EuclideanSpace ℝ (Fin 2)) ∉ planarHorizontalLine ∧
      ∃ w ∈ primalSol (convexNormalCone (planarHorizontalLine : Set (EuclideanSpace ℝ (Fin 2))))
          planarCoordProj1 (ofFun (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))) -
        primalSol (convexNormalCone (planarHorizontalLine : Set (EuclideanSpace ℝ (Fin 2))))
          planarCoordProj1 (ofFun (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))),
      ∃ v ∈ planarCoordProj1.adjoint ''
        dualSol (convexNormalCone (planarHorizontalLine : Set (EuclideanSpace ℝ (Fin 2))))
          planarCoordProj1 (ofFun (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))),
        w ≠ 0 ∧ v ≠ 0 ∧ ⟪w, v⟫_ℝ = 0 := by
  have hw_mem : WithLp.toLp 2 ![1, 0] ∈
      primalSol (convexNormalCone (planarHorizontalLine : Set (EuclideanSpace ℝ (Fin 2))))
        planarCoordProj1 (ofFun (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))) -
      primalSol (convexNormalCone (planarHorizontalLine : Set (EuclideanSpace ℝ (Fin 2))))
        planarCoordProj1 (ofFun (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))) := by
    rw [primalSol_planarHorizontalLine]
    refine ⟨WithLp.toLp 2 ![1, 1], ?_, WithLp.toLp 2 ![0, 1], ?_, ?_⟩
    · rw [SetLike.mem_coe, mem_planarHorizontalLine_iff]; simp
    · rw [SetLike.mem_coe, mem_planarHorizontalLine_iff]; simp
    · ext i; fin_cases i <;> simp
  have hv_mem : WithLp.toLp 2 ![0, 1] ∈ planarCoordProj1.adjoint ''
      dualSol (convexNormalCone (planarHorizontalLine : Set (EuclideanSpace ℝ (Fin 2))))
        planarCoordProj1 (ofFun (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))) := by
    rw [dualSol_planarHorizontalLine, adjoint_planarCoordProj1]
    refine ⟨WithLp.toLp 2 ![0, 1], rfl, ?_⟩
    ext i; fin_cases i <;> simp
  refine ⟨?_, WithLp.toLp 2 ![1, 0], hw_mem, WithLp.toLp 2 ![0, 1], hv_mem, ?_, ?_,
    inner_sub_primalSol_adjoint_dualSol_affineSubspace hw_mem hv_mem⟩
  · rw [mem_planarHorizontalLine_iff]
    simp
  · intro h0
    have h := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 0) h0
    simp at h
  · intro h0
    have h := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 1) h0
    simp at h

end PlanarBenchmarks

end Papers.arxiv_2412_11880
