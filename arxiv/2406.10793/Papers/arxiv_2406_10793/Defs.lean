module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ya-xiang Yuan, Yi Zhang, "Symplectic
   Extra-gradient Type Method for Solving General Non-monotone Inclusion Problem",
   arXiv:2406.10793, https://arxiv.org/abs/2406.10793. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.Cohypomonotone
public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone
public import PaperLib.Optimization.QuasiFejer.QuasiFejer

/-!
# Definitions, Algorithms, Lyapunov Functions, and Section 2 Bridges (`arxiv-2406.10793`)

Core iterative schemes, Lyapunov functions, maximal comonotonicity predicate, elementary Hilbert
space identities, and Section 2 weak-convergence / weak-closedness bridges for
Ya-xiang Yuan and Yi Zhang, *Symplectic Extra-gradient Type Method for Solving General Non-monotone
Inclusion Problem* (`arXiv:2406.10793`).

## Main declarations

- `IsMaximalComonotone`, `isMaximalComonotone_iff_maximal_graph`: maximal `ρ`-comonotonicity built
  on `MonotoneOperator.IsSetCohypomonotone (-ρ)`.
- `discreteOpial` (`prop:discreteopial`) and `weakClosed` (`prop:weakclosed`): Section 2 bridges.
- `sfbsStep*`, `sfbsStepLyap`: general `s`-step SFBS scheme
  (Eqs. (30)–(34), `eq:sfbsma`–`eq:sfbsme`) and Lyapunov function.
- `sfbs*`, `sfbsLyap`: SFBS method (`al:sfbsm`) and Lyapunov function (`lya:seg+`).
- `spegStep*`, `speg*`: general `s`-step and `1/L`-step SPEG+ schemes (`al:spegm`,
  `coro:fastpseg+`).
- `lineSearchSEG*`, `lineSearchSEGSum`, `lineSearchSEGLyap` (`al:linesearchseg+`, repaired
  resolvent parameter `L_k⁻¹`) and `lineSearchSPEG*` (`coro:linesearchspeg+`).
- `seg*`, `segLyap` (Eq. (9) `eq:seg`, Eq. (40) `eq:lyapunovseg`), `segVary*` (`al:segvary`), and
  `segConst*` (`al:segconstant`).
- `sseg*`, `ssegLyap`, `ssegPlus*`, `ssegPlusLyap` (Eqs. (50a)–(50d) `eq:ssega`–`eq:ssegd`,
  `al:sseg`).

## Source correspondence

- `Manuscript.tex:125-133` (`prop:discreteopial`, `prop:weakclosed`)
- `Manuscript.tex:195-245` (`eq:seg`, `al:sfbsm`, `lya:seg+`)
- `Manuscript.tex:400-465` (`al:spegm`, SPEG+ Lyapunov)
- `Manuscript.tex:578-584`, `730-752`, `768-774` (`eq:sfbsma`--`eq:sfbsme`,
  `lem:comonotoneconverge`, `coro:fastpseg+`)
- `Manuscript.tex:842-865`, `1007-1013` (`al:linesearchseg+`, `thm:linesearchseg+`,
  `coro:linesearchspeg+`)
- `Manuscript.tex:1095-1204`, `1325-1414` (`eq:lyapunovseg`, `al:segvary`, `al:segconstant`,
  `eq:ssega`--`eq:ssegd`, `al:sseg`)

## Formalization Notes

See `README.md#formalization-notes` for full details on discrepancies resolved in the
algorithmic definitions (`J_{(1/s)G}` vs `J_{s G}` at `L581`, `J_{L_k G}` vs `J_{L_k⁻¹ G}` at
`L852`, and step-`0` Lyapunov normalization in `coro:sseg+`).
-/

public section

namespace Papers.arxiv_2406_10793

open Filter Metric MonotoneOperator Optimization Topology VariationalAnalysis
open scoped InnerProductSpace

section Helpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Maximal `ρ`-comonotonicity of a set-valued operator `T : H → Set H`: `T` is `ρ`-comonotone
(`IsSetCohypomonotone (-ρ) T`) and no pair `(x, u)` outside `graph T` preserves
`ρ`-comonotonicity against all pairs in `graph T`. -/
def IsMaximalComonotone (ρ : ℝ) (T : H → Set H) : Prop :=
  IsSetCohypomonotone (-ρ) T ∧
    ∀ ⦃x u : H⦄, (∀ ⦃y v : H⦄, v ∈ T y → ρ * ‖u - v‖ ^ 2 ≤ ⟪u - v, x - y⟫_ℝ) → u ∈ T x

theorem isMaximalComonotone_def (ρ : ℝ) (T : H → Set H) :
    IsMaximalComonotone ρ T =
      (IsSetCohypomonotone (-ρ) T ∧
        ∀ ⦃x u : H⦄, (∀ ⦃y v : H⦄, v ∈ T y → ρ * ‖u - v‖ ^ 2 ≤ ⟪u - v, x - y⟫_ℝ) → u ∈ T x) :=
  (rfl)

@[simp]
theorem isMaximalComonotone_iff {ρ : ℝ} {T : H → Set H} :
    IsMaximalComonotone ρ T ↔
      IsSetCohypomonotone (-ρ) T ∧
        ∀ ⦃x u : H⦄, (∀ ⦃y v : H⦄, v ∈ T y → ρ * ‖u - v‖ ^ 2 ≤ ⟪u - v, x - y⟫_ℝ) → u ∈ T x :=
  (Iff.rfl)

/-- Extract `ρ`-comonotonicity (`IsSetCohypomonotone (-ρ)`) from `IsMaximalComonotone`. -/
theorem IsMaximalComonotone.isComonotone {ρ : ℝ} {T : H → Set H}
    (hT : IsMaximalComonotone ρ T) : IsSetCohypomonotone (-ρ) T :=
  (isMaximalComonotone_iff.mp hT).1

/-- Membership criterion for a maximally `ρ`-comonotone operator. -/
theorem IsMaximalComonotone.mem_of_comonotone {ρ : ℝ} {T : H → Set H}
    (hT : IsMaximalComonotone ρ T) {x u : H}
    (h : ∀ ⦃y v : H⦄, v ∈ T y → ρ * ‖u - v‖ ^ 2 ≤ ⟪u - v, x - y⟫_ℝ) : u ∈ T x :=
  (isMaximalComonotone_iff.mp hT).2 h

/-- Equivalence between `IsMaximalComonotone` and graph-inclusion maximality among
`ρ`-comonotone operators. -/
theorem isMaximalComonotone_iff_maximal_graph {ρ : ℝ} {T : H → Set H} :
    IsMaximalComonotone ρ T ↔
      IsSetCohypomonotone (-ρ) T ∧
        ∀ T' : H → Set H, IsSetCohypomonotone (-ρ) T' → graph T ⊆ graph T' →
          graph T' = graph T := by
  rw [isMaximalComonotone_iff]
  refine ⟨fun ⟨hcom, hmax⟩ ↦ ⟨hcom, fun T' hT' hsub ↦ ?_⟩,
      fun ⟨hcom, hgraph⟩ ↦ ⟨hcom, fun x u hu ↦ ?_⟩⟩
  · apply Set.Subset.antisymm _ hsub
    intro ⟨x, u⟩ hxu
    rw [mem_graph_iff] at hxu ⊢
    refine hmax fun y v hv ↦ ?_
    have hyv : (y, v) ∈ graph T' := hsub (mem_graph_iff.mpr hv)
    rw [mem_graph_iff] at hyv
    have hle := isSetCohypomonotone_iff.mp hT' hxu hyv
    rw [neg_neg] at hle
    exact hle
  · classical
    let T' : H → Set H := fun y ↦ if y = x then insert u (T x) else T y
    have hT' : IsSetCohypomonotone (-ρ) T' := by
      rw [isSetCohypomonotone_iff]
      intro a b p q hp hq
      rw [neg_neg]
      have hT_c : ∀ ⦃c d r s : H⦄, r ∈ T c → s ∈ T d → ρ * ‖r - s‖ ^ 2 ≤ ⟪r - s, c - d⟫_ℝ := by
        intro c d r s hr hs
        have hcd := isSetCohypomonotone_iff.mp hcom hr hs
        rwa [neg_neg] at hcd
      by_cases ha : a = x <;> by_cases hb : b = x
      · subst ha hb
        simp only [T', ↓reduceIte, Set.mem_insert_iff] at hp hq
        rcases hp with rfl | hp <;> rcases hq with rfl | hq
        · simp
        · have hle := hu hq
          rw [sub_self, inner_zero_right] at hle ⊢
          exact hle
        · have hle := hu hp
          rw [sub_self, inner_zero_right] at hle ⊢
          rwa [norm_sub_rev]
        · exact hT_c hp hq
      · subst ha
        simp only [T', ↓reduceIte, Set.mem_insert_iff, hb] at hp hq
        rcases hp with rfl | hp
        · exact hu hq
        · exact hT_c hp hq
      · subst hb
        simp only [T', ha, ↓reduceIte, Set.mem_insert_iff] at hp hq
        rcases hq with rfl | hq
        · have hle := hu hp
          rw [← neg_sub b a, ← neg_sub q p, inner_neg_neg, norm_neg]
          exact hle
        · exact hT_c hp hq
      · simp only [T', ha, hb, ↓reduceIte] at hp hq
        exact hT_c hp hq
    have hsub : graph T ⊆ graph T' := by
      intro ⟨y, v⟩ hyv
      rw [mem_graph_iff] at hyv ⊢
      by_cases hy : y = x
      · subst hy; simp [T', hyv]
      · simp [T', hy, hyv]
    have heq := hgraph T' hT' hsub
    have hmem : (x, u) ∈ graph T' := by simp [T', mem_graph_iff]
    rw [heq] at hmem
    exact hmem

/-- Discrete Opial lemma (`prop:discreteopial`): if `‖z k - z_star‖` converges for every
`z_star ∈ C` and every weak sequential cluster point of `z` lies in `C`, then `z` converges weakly
to a unique point in `C`. -/
theorem discreteOpial [CompleteSpace H] {C : Set H} (hC : C.Nonempty) {z : ℕ → H}
    (hlim : ∀ z_star ∈ C, ∃ l : ℝ, Tendsto (fun k ↦ ‖z k - z_star‖) atTop (𝓝 l))
    (hsub : weakSeqClusterSet z ⊆ C) :
    ∃! z_star : H, z_star ∈ C ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (z k)) atTop (𝓝 (toWeakSpace ℝ H z_star)) :=
  existsUnique_mem_and_tendsto_toWeakSpace_of_forall_tendsto_norm_sub hC hlim hsub

/-- Weak-strong demiclosedness (`prop:weakclosed`) for maximally monotone operators. -/
theorem weakClosed {T : H → Set H} (hT : IsMaximalMonotone T)
    {z v : ℕ → H} {z_star v_star : H}
    (hz : Tendsto (fun k ↦ toWeakSpace ℝ H (z k)) atTop (𝓝 (toWeakSpace ℝ H z_star)))
    (hv : Tendsto v atTop (𝓝 v_star)) (hmem : ∀ k, v k ∈ T (z k)) : v_star ∈ T z_star :=
  hT.mem_of_tendsto_toWeakSpace_of_tendsto hz hv hmem

omit [InnerProductSpace ℝ H] in
/-- Convert a norm-Lipschitz inequality on a seminormed group into a `LipschitzWith` predicate. -/
theorem lipschitzWith_of_norm_sub_le {E : Type*} [SeminormedAddCommGroup E] {F : E → E} {L : ℝ}
    (hL : 0 ≤ L) (hF : ∀ x y : E, ‖F x - F y‖ ≤ L * ‖x - y‖) : LipschitzWith ⟨L, hL⟩ F := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  change ‖F x - F y‖ ≤ L * ‖x - y‖
  exact hF x y

/-- Negated inner-product polarization identity used throughout Lyapunov derivations. -/
theorem real_inner_neg_eq (a b : H) :
    -⟪a, b⟫_ℝ = (1 / 2 : ℝ) * (‖a - b‖ ^ 2 - ‖a‖ ^ 2 - ‖b‖ ^ 2) := by
  rw [norm_sub_sq_real]
  ring

/-- Difference of half-squared norms identity (Eq. (18) `eq:normdifference`). -/
theorem half_norm_sq_sub_half_norm_sq (a b : H) :
    (1 / 2 : ℝ) * ‖a‖ ^ 2 - (1 / 2 : ℝ) * ‖b‖ ^ 2 =
      ⟪a - b, b⟫_ℝ + (1 / 2 : ℝ) * ‖a - b‖ ^ 2 := by
  have h1 : ‖a‖ ^ 2 = ‖(a - b) + b‖ ^ 2 := by simp
  rw [h1, norm_add_sq_real]
  ring

/-- Weighted Cauchy-Schwarz bound (Eq. (35) `eq:errorestimation`): for `C₁ > 1`,
`‖x + y‖ ^ 2 ≤ (C₁ / (C₁ - 1)) * ‖x‖ ^ 2 + C₁ * ‖y‖ ^ 2`. -/
theorem norm_add_sq_le_weighted {C₁ : ℝ} (hC₁ : 1 < C₁) (x y : H) :
    ‖x + y‖ ^ 2 ≤ (C₁ / (C₁ - 1)) * ‖x‖ ^ 2 + C₁ * ‖y‖ ^ 2 := by
  have hsub : 0 < C₁ - 1 := sub_pos.mpr hC₁
  have hsq : 0 ≤ ‖(1 / Real.sqrt (C₁ - 1)) • x - Real.sqrt (C₁ - 1) • y‖ ^ 2 :=
    sq_nonneg _
  rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow, one_div_pow,
    Real.sq_sqrt hsub.le, real_inner_smul_left, real_inner_smul_right] at hsq
  have hcanc : 2 * (1 / Real.sqrt (C₁ - 1)) * (Real.sqrt (C₁ - 1) * ⟪x, y⟫_ℝ) =
      2 * ⟪x, y⟫_ℝ := by
    field_simp
  rw [norm_add_sq_real]
  have hcross : 2 * ⟪x, y⟫_ℝ ≤ (1 / (C₁ - 1)) * ‖x‖ ^ 2 + (C₁ - 1) * ‖y‖ ^ 2 := by
    linarith [hsq, hcanc]
  have hcoef : C₁ / (C₁ - 1) = 1 + 1 / (C₁ - 1) := by
    field_simp
    ring
  rw [hcoef]
  linarith

omit [InnerProductSpace ℝ H] in
/-- Distance to a set `S` is bounded above by the norm difference to any `z_star ∈ S`. -/
theorem infDist_le_norm_of_mem {S : Set H} {z z_star : H} (hz : z_star ∈ S) :
    infDist z S ≤ ‖z - z_star‖ := by
  rw [← dist_eq_norm]
  exact infDist_le_dist_of_mem hz

omit [InnerProductSpace ℝ H] in
/-- Infimal residual bound `infDist 0 (opAdd (ofFun F) G z) ≤ ‖F z + g‖` when `g ∈ G z`. -/
theorem infDist_zero_opAdd_le_norm {F : H → H} {G : H → Set H} {z g : H} (hg : g ∈ G z) :
    infDist 0 (opAdd (ofFun F) G z) ≤ ‖F z + g‖ := by
  have hmem : F z + g ∈ opAdd (ofFun F) G z := ⟨F z, rfl, g, hg, rfl⟩
  simpa [dist_zero_left] using infDist_le_dist_of_mem (x := (0 : H)) hmem

end Helpers

/-! ## General `s`-Step SFBS and SFBS (`al:sfbsm`) -/

section SFBS

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private noncomputable def sfbsStepTriple (F : H → H) (G : H → Set H) (s ρ r D : ℝ)
    (z₀ : H) : ℕ → H × H × H
  | 0 => (z₀, 0, z₀)
  | k + 1 =>
    let p := sfbsStepTriple F G s ρ r D z₀ k
    let zTilde := ((k : ℝ) / ((k : ℝ) + r)) • p.1 + (r / ((k : ℝ) + r)) • p.2.2
    let zHalf := zTilde - (((k : ℝ) / ((k : ℝ) + r)) * (s + 2 * ρ)) • (F p.1 + p.2.1)
    let arg := zTilde - s • F zHalf - (((k : ℝ) / ((k : ℝ) + r)) * (2 * ρ)) • (F p.1 + p.2.1)
    let zNext := resolvent G s arg
    let gNext := s⁻¹ • (arg - zNext)
    let uNext := p.2.2 - (D / r) • (F zNext + gNext)
    (zNext, gNext, uNext)

/-- Main iterate `z_k` of the general `s`-step SFBS scheme
(Eqs. (30)–(34) `eq:sfbsma`–`eq:sfbsme`), using `resolvent G s` so that
`s⁻¹ • (arg - z_{k+1}) ∈ G(z_{k+1})`. -/
noncomputable def sfbsStepZ (F : H → H) (G : H → Set H) (s ρ r D : ℝ) (z₀ : H) (k : ℕ) : H :=
  (sfbsStepTriple F G s ρ r D z₀ k).1

/-- Dual auxiliary iterate `\tilde{G}_k` of the general `s`-step SFBS scheme. -/
noncomputable def sfbsStepGTilde (F : H → H) (G : H → Set H) (s ρ r D : ℝ) (z₀ : H) (k : ℕ) : H :=
  (sfbsStepTriple F G s ρ r D z₀ k).2.1

/-- Symplectic momentum iterate `u_k` of the general `s`-step SFBS scheme. -/
noncomputable def sfbsStepU (F : H → H) (G : H → Set H) (s ρ r D : ℝ) (z₀ : H) (k : ℕ) : H :=
  (sfbsStepTriple F G s ρ r D z₀ k).2.2

/-- Extrapolation anchor `\tilde{z}_{k+1}` of the general `s`-step SFBS scheme. -/
noncomputable def sfbsStepZTilde (F : H → H) (G : H → Set H) (s ρ r D : ℝ) (z₀ : H) (k : ℕ) : H :=
  ((k : ℝ) / ((k : ℝ) + r)) • sfbsStepZ F G s ρ r D z₀ k +
    (r / ((k : ℝ) + r)) • sfbsStepU F G s ρ r D z₀ k

/-- Midpoint iterate `z_{k+1/2}` of the general `s`-step SFBS scheme. -/
noncomputable def sfbsStepZHalf (F : H → H) (G : H → Set H) (s ρ r D : ℝ) (z₀ : H) (k : ℕ) : H :=
  sfbsStepZTilde F G s ρ r D z₀ k -
    (((k : ℝ) / ((k : ℝ) + r)) * (s + 2 * ρ)) •
      (F (sfbsStepZ F G s ρ r D z₀ k) + sfbsStepGTilde F G s ρ r D z₀ k)

theorem sfbsStepZTilde_def (F : H → H) (G : H → Set H) (s ρ r D : ℝ) (z₀ : H) (k : ℕ) :
    sfbsStepZTilde F G s ρ r D z₀ k =
      ((k : ℝ) / ((k : ℝ) + r)) • sfbsStepZ F G s ρ r D z₀ k +
        (r / ((k : ℝ) + r)) • sfbsStepU F G s ρ r D z₀ k := (rfl)

theorem sfbsStepZHalf_def (F : H → H) (G : H → Set H) (s ρ r D : ℝ) (z₀ : H) (k : ℕ) :
    sfbsStepZHalf F G s ρ r D z₀ k =
      sfbsStepZTilde F G s ρ r D z₀ k -
        (((k : ℝ) / ((k : ℝ) + r)) * (s + 2 * ρ)) •
          (F (sfbsStepZ F G s ρ r D z₀ k) + sfbsStepGTilde F G s ρ r D z₀ k) := (rfl)

@[simp]
theorem sfbsStepZ_zero (F : H → H) (G : H → Set H) (s ρ r D : ℝ) (z₀ : H) :
    sfbsStepZ F G s ρ r D z₀ 0 = z₀ := (rfl)

@[simp]
theorem sfbsStepGTilde_zero (F : H → H) (G : H → Set H) (s ρ r D : ℝ) (z₀ : H) :
    sfbsStepGTilde F G s ρ r D z₀ 0 = 0 := (rfl)

@[simp]
theorem sfbsStepU_zero (F : H → H) (G : H → Set H) (s ρ r D : ℝ) (z₀ : H) :
    sfbsStepU F G s ρ r D z₀ 0 = z₀ := (rfl)

theorem sfbsStepZ_succ (F : H → H) (G : H → Set H) (s ρ r D : ℝ) (z₀ : H) (k : ℕ) :
    sfbsStepZ F G s ρ r D z₀ (k + 1) =
      resolvent G s
        (sfbsStepZTilde F G s ρ r D z₀ k - s • F (sfbsStepZHalf F G s ρ r D z₀ k) -
          (((k : ℝ) / ((k : ℝ) + r)) * (2 * ρ)) •
            (F (sfbsStepZ F G s ρ r D z₀ k) + sfbsStepGTilde F G s ρ r D z₀ k)) :=
  (rfl)

theorem sfbsStepGTilde_succ (F : H → H) (G : H → Set H) (s ρ r D : ℝ) (z₀ : H) (k : ℕ) :
    sfbsStepGTilde F G s ρ r D z₀ (k + 1) =
      s⁻¹ •
        (sfbsStepZTilde F G s ρ r D z₀ k - sfbsStepZ F G s ρ r D z₀ (k + 1) -
          s • F (sfbsStepZHalf F G s ρ r D z₀ k) -
          (((k : ℝ) / ((k : ℝ) + r)) * (2 * ρ)) •
            (F (sfbsStepZ F G s ρ r D z₀ k) + sfbsStepGTilde F G s ρ r D z₀ k)) := by
  change s⁻¹ • ((sfbsStepZTilde F G s ρ r D z₀ k - s • F (sfbsStepZHalf F G s ρ r D z₀ k) -
    (((k : ℝ) / ((k : ℝ) + r)) * (2 * ρ)) •
      (F (sfbsStepZ F G s ρ r D z₀ k) + sfbsStepGTilde F G s ρ r D z₀ k)) -
    sfbsStepZ F G s ρ r D z₀ (k + 1)) = _
  congr 1
  abel

theorem sfbsStepU_succ (F : H → H) (G : H → Set H) (s ρ r D : ℝ) (z₀ : H) (k : ℕ) :
    sfbsStepU F G s ρ r D z₀ (k + 1) =
      sfbsStepU F G s ρ r D z₀ k -
        (D / r) • (F (sfbsStepZ F G s ρ r D z₀ (k + 1)) +
          sfbsStepGTilde F G s ρ r D z₀ (k + 1)) := (rfl)

/-- Resolvent inclusion `sfbsStepGTilde ... (k + 1) ∈ G (sfbsStepZ ... (k + 1))`. -/
theorem sfbsStepGTilde_mem_succ [CompleteSpace H] {F : H → H} {G : H → Set H}
    (hG : IsMaximalMonotone G) {s : ℝ} (hs : 0 < s) (ρ r D : ℝ) (z₀ : H) (k : ℕ) :
    sfbsStepGTilde F G s ρ r D z₀ (k + 1) ∈ G (sfbsStepZ F G s ρ r D z₀ (k + 1)) := by
  change s⁻¹ • (_ - sfbsStepZ F G s ρ r D z₀ (k + 1)) ∈ G (sfbsStepZ F G s ρ r D z₀ (k + 1))
  exact hG.sub_resolvent_mem hs _

/-- Inclusion `F z_{k+1} + \tilde{G}_{k+1} ∈ (F + G)(z_{k+1})` for all `k`. -/
theorem sfbsStepTildeT_mem_succ [CompleteSpace H] {F : H → H} {G : H → Set H}
    (hG : IsMaximalMonotone G) {s : ℝ} (hs : 0 < s) (ρ r D : ℝ) (z₀ : H) (k : ℕ) :
    F (sfbsStepZ F G s ρ r D z₀ (k + 1)) + sfbsStepGTilde F G s ρ r D z₀ (k + 1) ∈
      opAdd (ofFun F) G (sfbsStepZ F G s ρ r D z₀ (k + 1)) :=
  ⟨F _, rfl, _, sfbsStepGTilde_mem_succ hG hs ρ r D z₀ k, rfl⟩

/-- Lyapunov function for the general `s`-step SFBS scheme (Eq. (11) `lya:seg+` with `s` in place
of `1 / L`). -/
noncomputable def sfbsStepLyap (F : H → H) (G : H → Set H) (s ρ r D : ℝ) (z₀ z_star : H)
    (k : ℕ) : ℝ :=
  (D * (k : ℝ) ^ 2 * s / 2 + ρ * D * (k : ℝ) * ((k : ℝ) - r)) *
      ‖F (sfbsStepZ F G s ρ r D z₀ k) + sfbsStepGTilde F G s ρ r D z₀ k‖ ^ 2 +
    D * r * (k : ℝ) *
      ⟪F (sfbsStepZ F G s ρ r D z₀ k) + sfbsStepGTilde F G s ρ r D z₀ k,
        sfbsStepZ F G s ρ r D z₀ k - sfbsStepU F G s ρ r D z₀ k⟫_ℝ +
    ((r ^ 3 - r ^ 2) / 2) * ‖sfbsStepU F G s ρ r D z₀ k - z_star‖ ^ 2

theorem sfbsStepLyap_def (F : H → H) (G : H → Set H) (s ρ r D : ℝ) (z₀ z_star : H) (k : ℕ) :
    sfbsStepLyap F G s ρ r D z₀ z_star k =
      (D * (k : ℝ) ^ 2 * s / 2 + ρ * D * (k : ℝ) * ((k : ℝ) - r)) *
          ‖F (sfbsStepZ F G s ρ r D z₀ k) + sfbsStepGTilde F G s ρ r D z₀ k‖ ^ 2 +
        D * r * (k : ℝ) *
          ⟪F (sfbsStepZ F G s ρ r D z₀ k) + sfbsStepGTilde F G s ρ r D z₀ k,
            sfbsStepZ F G s ρ r D z₀ k - sfbsStepU F G s ρ r D z₀ k⟫_ℝ +
        ((r ^ 3 - r ^ 2) / 2) * ‖sfbsStepU F G s ρ r D z₀ k - z_star‖ ^ 2 := (rfl)

@[simp]
theorem sfbsStepLyap_zero (F : H → H) (G : H → Set H) (s ρ r D : ℝ) (z₀ z_star : H) :
    sfbsStepLyap F G s ρ r D z₀ z_star 0 = ((r ^ 3 - r ^ 2) / 2) * ‖z₀ - z_star‖ ^ 2 := by
  simp [sfbsStepLyap_def]

/-- Main iterate `z_k` of SFBS (`al:sfbsm`), corresponding to `s = 1 / L`. -/
noncomputable def sfbsZ (F : H → H) (G : H → Set H) (L ρ r D : ℝ) (z₀ : H) (k : ℕ) : H :=
  sfbsStepZ F G (1 / L) ρ r D z₀ k

/-- Dual auxiliary iterate `\tilde{G}_k` of SFBS (`al:sfbsm`). -/
noncomputable def sfbsGTilde (F : H → H) (G : H → Set H) (L ρ r D : ℝ) (z₀ : H) (k : ℕ) : H :=
  sfbsStepGTilde F G (1 / L) ρ r D z₀ k

/-- Momentum iterate `u_k` of SFBS (`al:sfbsm`). -/
noncomputable def sfbsU (F : H → H) (G : H → Set H) (L ρ r D : ℝ) (z₀ : H) (k : ℕ) : H :=
  sfbsStepU F G (1 / L) ρ r D z₀ k

/-- Extrapolation anchor `\tilde{z}_{k+1}` of SFBS (`al:sfbsm`). -/
noncomputable def sfbsZTilde (F : H → H) (G : H → Set H) (L ρ r D : ℝ) (z₀ : H) (k : ℕ) : H :=
  sfbsStepZTilde F G (1 / L) ρ r D z₀ k

/-- Midpoint iterate `z_{k+1/2}` of SFBS (`al:sfbsm`). -/
noncomputable def sfbsZHalf (F : H → H) (G : H → Set H) (L ρ r D : ℝ) (z₀ : H) (k : ℕ) : H :=
  sfbsStepZHalf F G (1 / L) ρ r D z₀ k

/-- Lyapunov function for SFBS (Eq. (11) `lya:seg+`). -/
noncomputable def sfbsLyap (F : H → H) (G : H → Set H) (L ρ r D : ℝ) (z₀ z_star : H)
    (k : ℕ) : ℝ :=
  sfbsStepLyap F G (1 / L) ρ r D z₀ z_star k

theorem sfbsZ_def (F : H → H) (G : H → Set H) (L ρ r D : ℝ) (z₀ : H) (k : ℕ) :
    sfbsZ F G L ρ r D z₀ k = sfbsStepZ F G (1 / L) ρ r D z₀ k := (rfl)

theorem sfbsGTilde_def (F : H → H) (G : H → Set H) (L ρ r D : ℝ) (z₀ : H) (k : ℕ) :
    sfbsGTilde F G L ρ r D z₀ k = sfbsStepGTilde F G (1 / L) ρ r D z₀ k := (rfl)

theorem sfbsU_def (F : H → H) (G : H → Set H) (L ρ r D : ℝ) (z₀ : H) (k : ℕ) :
    sfbsU F G L ρ r D z₀ k = sfbsStepU F G (1 / L) ρ r D z₀ k := (rfl)

theorem sfbsZTilde_def (F : H → H) (G : H → Set H) (L ρ r D : ℝ) (z₀ : H) (k : ℕ) :
    sfbsZTilde F G L ρ r D z₀ k = sfbsStepZTilde F G (1 / L) ρ r D z₀ k := (rfl)

theorem sfbsZHalf_def (F : H → H) (G : H → Set H) (L ρ r D : ℝ) (z₀ : H) (k : ℕ) :
    sfbsZHalf F G L ρ r D z₀ k = sfbsStepZHalf F G (1 / L) ρ r D z₀ k := (rfl)

theorem sfbsLyap_def (F : H → H) (G : H → Set H) (L ρ r D : ℝ) (z₀ z_star : H) (k : ℕ) :
    sfbsLyap F G L ρ r D z₀ z_star k = sfbsStepLyap F G (1 / L) ρ r D z₀ z_star k := (rfl)

@[simp]
theorem sfbsZ_zero (F : H → H) (G : H → Set H) (L ρ r D : ℝ) (z₀ : H) :
    sfbsZ F G L ρ r D z₀ 0 = z₀ := (rfl)

@[simp]
theorem sfbsGTilde_zero (F : H → H) (G : H → Set H) (L ρ r D : ℝ) (z₀ : H) :
    sfbsGTilde F G L ρ r D z₀ 0 = 0 := (rfl)

@[simp]
theorem sfbsU_zero (F : H → H) (G : H → Set H) (L ρ r D : ℝ) (z₀ : H) :
    sfbsU F G L ρ r D z₀ 0 = z₀ := (rfl)

@[simp]
theorem sfbsLyap_zero (F : H → H) (G : H → Set H) (L ρ r D : ℝ) (z₀ z_star : H) :
    sfbsLyap F G L ρ r D z₀ z_star 0 = ((r ^ 3 - r ^ 2) / 2) * ‖z₀ - z_star‖ ^ 2 := by
  simp [sfbsLyap_def]

end SFBS

/-! ## General `s`-Step SPEG+ and SPEG+ (`al:spegm`, `coro:fastpseg+`) -/

section SPEG

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private noncomputable def spegStepTriple (F : H → H) (C : Set H) (s r D : ℝ)
    (z₀ : H) : ℕ → H × H × H
  | 0 => (z₀, 0, z₀)
  | k + 1 =>
    let p := spegStepTriple F C s r D z₀ k
    let zTilde := ((k : ℝ) / ((k : ℝ) + r)) • p.1 + (r / ((k : ℝ) + r)) • p.2.2
    let zHalf := nearestPointProj C (zTilde - (((k : ℝ) * s) / ((k : ℝ) + r)) • F p.1)
    let arg := zTilde - s • F zHalf
    let zNext := nearestPointProj C arg
    let cNext := s⁻¹ • (arg - zNext)
    let uNext := p.2.2 - (D / r) • (F zNext + cNext)
    (zNext, cNext, uNext)

/-- Main iterate `z_k` of the general `s`-step SPEG+ scheme (`coro:fastpseg+`). -/
noncomputable def spegStepZ (F : H → H) (C : Set H) (s r D : ℝ) (z₀ : H) (k : ℕ) : H :=
  (spegStepTriple F C s r D z₀ k).1

/-- Dual normal-cone iterate `\tilde{C}_k` of the general `s`-step SPEG+ scheme. -/
noncomputable def spegStepCTilde (F : H → H) (C : Set H) (s r D : ℝ) (z₀ : H) (k : ℕ) : H :=
  (spegStepTriple F C s r D z₀ k).2.1

/-- Momentum iterate `u_k` of the general `s`-step SPEG+ scheme. -/
noncomputable def spegStepU (F : H → H) (C : Set H) (s r D : ℝ) (z₀ : H) (k : ℕ) : H :=
  (spegStepTriple F C s r D z₀ k).2.2

/-- Extrapolation anchor `\tilde{z}_{k+1}` of the general `s`-step SPEG+ scheme. -/
noncomputable def spegStepZTilde (F : H → H) (C : Set H) (s r D : ℝ) (z₀ : H) (k : ℕ) : H :=
  ((k : ℝ) / ((k : ℝ) + r)) • spegStepZ F C s r D z₀ k +
    (r / ((k : ℝ) + r)) • spegStepU F C s r D z₀ k

/-- Midpoint iterate `z_{k+1/2}` of the general `s`-step SPEG+ scheme. -/
noncomputable def spegStepZHalf (F : H → H) (C : Set H) (s r D : ℝ) (z₀ : H) (k : ℕ) : H :=
  nearestPointProj C
    (spegStepZTilde F C s r D z₀ k -
      (((k : ℝ) * s) / ((k : ℝ) + r)) • F (spegStepZ F C s r D z₀ k))

/-- Midpoint normal-cone element `\tilde{C}_{k+1/2}` (`Manuscript.tex:435`) of `s`-step SPEG+. -/
noncomputable def spegStepCHalfTilde (F : H → H) (C : Set H) (s r D : ℝ) (z₀ : H) (k : ℕ) : H :=
  s⁻¹ •
    (spegStepZTilde F C s r D z₀ k -
      (((k : ℝ) * s) / ((k : ℝ) + r)) • F (spegStepZ F C s r D z₀ k) -
      spegStepZHalf F C s r D z₀ k)

theorem spegStepZTilde_def (F : H → H) (C : Set H) (s r D : ℝ) (z₀ : H) (k : ℕ) :
    spegStepZTilde F C s r D z₀ k =
      ((k : ℝ) / ((k : ℝ) + r)) • spegStepZ F C s r D z₀ k +
        (r / ((k : ℝ) + r)) • spegStepU F C s r D z₀ k := (rfl)

theorem spegStepZHalf_def (F : H → H) (C : Set H) (s r D : ℝ) (z₀ : H) (k : ℕ) :
    spegStepZHalf F C s r D z₀ k =
      nearestPointProj C
        (spegStepZTilde F C s r D z₀ k -
          (((k : ℝ) * s) / ((k : ℝ) + r)) • F (spegStepZ F C s r D z₀ k)) := (rfl)

theorem spegStepCHalfTilde_def (F : H → H) (C : Set H) (s r D : ℝ) (z₀ : H) (k : ℕ) :
    spegStepCHalfTilde F C s r D z₀ k =
      s⁻¹ •
        (spegStepZTilde F C s r D z₀ k -
          (((k : ℝ) * s) / ((k : ℝ) + r)) • F (spegStepZ F C s r D z₀ k) -
          spegStepZHalf F C s r D z₀ k) := (rfl)

@[simp]
theorem spegStepZ_zero (F : H → H) (C : Set H) (s r D : ℝ) (z₀ : H) :
    spegStepZ F C s r D z₀ 0 = z₀ := (rfl)

@[simp]
theorem spegStepCTilde_zero (F : H → H) (C : Set H) (s r D : ℝ) (z₀ : H) :
    spegStepCTilde F C s r D z₀ 0 = 0 := (rfl)

@[simp]
theorem spegStepU_zero (F : H → H) (C : Set H) (s r D : ℝ) (z₀ : H) :
    spegStepU F C s r D z₀ 0 = z₀ := (rfl)

theorem spegStepZ_succ (F : H → H) (C : Set H) (s r D : ℝ) (z₀ : H) (k : ℕ) :
    spegStepZ F C s r D z₀ (k + 1) =
      nearestPointProj C (spegStepZTilde F C s r D z₀ k - s • F (spegStepZHalf F C s r D z₀ k)) :=
  (rfl)

theorem spegStepCTilde_succ (F : H → H) (C : Set H) (s r D : ℝ) (z₀ : H) (k : ℕ) :
    spegStepCTilde F C s r D z₀ (k + 1) =
      s⁻¹ •
        (spegStepZTilde F C s r D z₀ k - s • F (spegStepZHalf F C s r D z₀ k) -
          spegStepZ F C s r D z₀ (k + 1)) := (rfl)

theorem spegStepU_succ (F : H → H) (C : Set H) (s r D : ℝ) (z₀ : H) (k : ℕ) :
    spegStepU F C s r D z₀ (k + 1) =
      spegStepU F C s r D z₀ k -
        (D / r) • (F (spegStepZ F C s r D z₀ (k + 1)) +
          spegStepCTilde F C s r D z₀ (k + 1)) := (rfl)

/-- Feasibility `spegStepZ ... (k + 1) ∈ C` on a nonempty closed convex set `C`. -/
theorem spegStepZ_mem_succ [CompleteSpace H] {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (F : H → H) (s r D : ℝ) (z₀ : H) (k : ℕ) :
    spegStepZ F C s r D z₀ (k + 1) ∈ C := by
  refine nearestPointProj_mem_of_mem_unpSet ?_
  rw [unpSet_eq_univ_of_isClosed_convex hC_ne hC_closed hC_conv]
  trivial

/-- Feasibility `spegStepZHalf ... k ∈ C` on a nonempty closed convex set `C`. -/
theorem spegStepZHalf_mem [CompleteSpace H] {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (F : H → H) (s r D : ℝ) (z₀ : H) (k : ℕ) :
    spegStepZHalf F C s r D z₀ k ∈ C := by
  refine nearestPointProj_mem_of_mem_unpSet ?_
  rw [unpSet_eq_univ_of_isClosed_convex hC_ne hC_closed hC_conv]
  trivial

/-- Normal-cone membership `spegStepCTilde ... (k + 1) ∈ N_C(z_{k+1})`. -/
theorem spegStepCTilde_mem_succ [CompleteSpace H] {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (F : H → H) {s : ℝ} (hs : 0 < s)
    (r D : ℝ) (z₀ : H) (k : ℕ) :
    spegStepCTilde F C s r D z₀ (k + 1) ∈ convexNormalCone C (spegStepZ F C s r D z₀ (k + 1)) := by
  rw [spegStepCTilde_succ, spegStepZ_succ]
  exact smul_mem_convexNormalCone (inv_nonneg.mpr hs.le)
    (sub_mem_convexNormalCone_of_nearestPointProj hC_ne hC_closed hC_conv _)

/-- Normal-cone membership `spegStepCHalfTilde ... k ∈ N_C(z_{k+1/2})`. -/
theorem spegStepCHalfTilde_mem [CompleteSpace H] {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (F : H → H) {s : ℝ} (hs : 0 < s)
    (r D : ℝ) (z₀ : H) (k : ℕ) :
    spegStepCHalfTilde F C s r D z₀ k ∈ convexNormalCone C (spegStepZHalf F C s r D z₀ k) := by
  rw [spegStepCHalfTilde_def, spegStepZHalf_def]
  exact smul_mem_convexNormalCone (inv_nonneg.mpr hs.le)
    (sub_mem_convexNormalCone_of_nearestPointProj hC_ne hC_closed hC_conv _)

/-- Inclusion `F z_{k+1} + \tilde{C}_{k+1} ∈ (F + N_C)(z_{k+1})`. -/
theorem spegStepTildeT_mem_succ [CompleteSpace H] {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (F : H → H) {s : ℝ} (hs : 0 < s)
    (r D : ℝ) (z₀ : H) (k : ℕ) :
    F (spegStepZ F C s r D z₀ (k + 1)) + spegStepCTilde F C s r D z₀ (k + 1) ∈
      opAdd (ofFun F) (convexNormalCone C) (spegStepZ F C s r D z₀ (k + 1)) :=
  ⟨F _, rfl, _, spegStepCTilde_mem_succ hC_ne hC_closed hC_conv F hs r D z₀ k, rfl⟩

/-- Lyapunov function for the general `s`-step SPEG+ scheme. -/
noncomputable def spegStepLyap (F : H → H) (C : Set H) (s r D : ℝ) (z₀ z_star : H)
    (k : ℕ) : ℝ :=
  (D * (k : ℝ) ^ 2 * s / 2) *
      ‖F (spegStepZ F C s r D z₀ k) + spegStepCTilde F C s r D z₀ k‖ ^ 2 +
    D * r * (k : ℝ) *
      ⟪F (spegStepZ F C s r D z₀ k) + spegStepCTilde F C s r D z₀ k,
        spegStepZ F C s r D z₀ k - spegStepU F C s r D z₀ k⟫_ℝ +
    ((r ^ 3 - r ^ 2) / 2) * ‖spegStepU F C s r D z₀ k - z_star‖ ^ 2

theorem spegStepLyap_def (F : H → H) (C : Set H) (s r D : ℝ) (z₀ z_star : H) (k : ℕ) :
    spegStepLyap F C s r D z₀ z_star k =
      (D * (k : ℝ) ^ 2 * s / 2) *
          ‖F (spegStepZ F C s r D z₀ k) + spegStepCTilde F C s r D z₀ k‖ ^ 2 +
        D * r * (k : ℝ) *
          ⟪F (spegStepZ F C s r D z₀ k) + spegStepCTilde F C s r D z₀ k,
            spegStepZ F C s r D z₀ k - spegStepU F C s r D z₀ k⟫_ℝ +
        ((r ^ 3 - r ^ 2) / 2) * ‖spegStepU F C s r D z₀ k - z_star‖ ^ 2 := (rfl)

@[simp]
theorem spegStepLyap_zero (F : H → H) (C : Set H) (s r D : ℝ) (z₀ z_star : H) :
    spegStepLyap F C s r D z₀ z_star 0 = ((r ^ 3 - r ^ 2) / 2) * ‖z₀ - z_star‖ ^ 2 := by
  simp [spegStepLyap_def]

/-- Main iterate `z_k` of SPEG+ (`al:spegm`), corresponding to `s = 1 / L`. -/
noncomputable def spegZ (F : H → H) (C : Set H) (L r D : ℝ) (z₀ : H) (k : ℕ) : H :=
  spegStepZ F C (1 / L) r D z₀ k

/-- Dual normal-cone iterate `\tilde{C}_k` of SPEG+ (`al:spegm`). -/
noncomputable def spegCTilde (F : H → H) (C : Set H) (L r D : ℝ) (z₀ : H) (k : ℕ) : H :=
  spegStepCTilde F C (1 / L) r D z₀ k

/-- Momentum iterate `u_k` of SPEG+ (`al:spegm`). -/
noncomputable def spegU (F : H → H) (C : Set H) (L r D : ℝ) (z₀ : H) (k : ℕ) : H :=
  spegStepU F C (1 / L) r D z₀ k

/-- Extrapolation anchor `\tilde{z}_{k+1}` of SPEG+ (`al:spegm`). -/
noncomputable def spegZTilde (F : H → H) (C : Set H) (L r D : ℝ) (z₀ : H) (k : ℕ) : H :=
  spegStepZTilde F C (1 / L) r D z₀ k

/-- Midpoint iterate `z_{k+1/2}` of SPEG+ (`al:spegm`). -/
noncomputable def spegZHalf (F : H → H) (C : Set H) (L r D : ℝ) (z₀ : H) (k : ℕ) : H :=
  spegStepZHalf F C (1 / L) r D z₀ k

/-- Midpoint normal-cone element `\tilde{C}_{k+1/2}` of SPEG+ (`Manuscript.tex:435`). -/
noncomputable def spegCHalfTilde (F : H → H) (C : Set H) (L r D : ℝ) (z₀ : H) (k : ℕ) : H :=
  spegStepCHalfTilde F C (1 / L) r D z₀ k

/-- Lyapunov function for SPEG+ (`Manuscript.tex:464`). -/
noncomputable def spegLyap (F : H → H) (C : Set H) (L r D : ℝ) (z₀ z_star : H) (k : ℕ) : ℝ :=
  spegStepLyap F C (1 / L) r D z₀ z_star k

theorem spegZ_def (F : H → H) (C : Set H) (L r D : ℝ) (z₀ : H) (k : ℕ) :
    spegZ F C L r D z₀ k = spegStepZ F C (1 / L) r D z₀ k := (rfl)

theorem spegCTilde_def (F : H → H) (C : Set H) (L r D : ℝ) (z₀ : H) (k : ℕ) :
    spegCTilde F C L r D z₀ k = spegStepCTilde F C (1 / L) r D z₀ k := (rfl)

theorem spegU_def (F : H → H) (C : Set H) (L r D : ℝ) (z₀ : H) (k : ℕ) :
    spegU F C L r D z₀ k = spegStepU F C (1 / L) r D z₀ k := (rfl)

theorem spegZTilde_def (F : H → H) (C : Set H) (L r D : ℝ) (z₀ : H) (k : ℕ) :
    spegZTilde F C L r D z₀ k = spegStepZTilde F C (1 / L) r D z₀ k := (rfl)

theorem spegZHalf_def (F : H → H) (C : Set H) (L r D : ℝ) (z₀ : H) (k : ℕ) :
    spegZHalf F C L r D z₀ k = spegStepZHalf F C (1 / L) r D z₀ k := (rfl)

theorem spegCHalfTilde_def (F : H → H) (C : Set H) (L r D : ℝ) (z₀ : H) (k : ℕ) :
    spegCHalfTilde F C L r D z₀ k = spegStepCHalfTilde F C (1 / L) r D z₀ k := (rfl)

theorem spegLyap_def (F : H → H) (C : Set H) (L r D : ℝ) (z₀ z_star : H) (k : ℕ) :
    spegLyap F C L r D z₀ z_star k = spegStepLyap F C (1 / L) r D z₀ z_star k := (rfl)

@[simp]
theorem spegZ_zero (F : H → H) (C : Set H) (L r D : ℝ) (z₀ : H) :
    spegZ F C L r D z₀ 0 = z₀ := (rfl)

@[simp]
theorem spegCTilde_zero (F : H → H) (C : Set H) (L r D : ℝ) (z₀ : H) :
    spegCTilde F C L r D z₀ 0 = 0 := (rfl)

@[simp]
theorem spegU_zero (F : H → H) (C : Set H) (L r D : ℝ) (z₀ : H) :
    spegU F C L r D z₀ 0 = z₀ := (rfl)

@[simp]
theorem spegLyap_zero (F : H → H) (C : Set H) (L r D : ℝ) (z₀ z_star : H) :
    spegLyap F C L r D z₀ z_star 0 = ((r ^ 3 - r ^ 2) / 2) * ‖z₀ - z_star‖ ^ 2 := by
  simp [spegLyap_def]

end SPEG

/-! ## Line Search SEG+ (`al:linesearchseg+`) and Line Search SPEG+ (`coro:linesearchspeg+`) -/

section LineSearch

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private noncomputable def lineSearchSEGTriple (F : H → H) (G : H → Set H) (α L ρ : ℕ → ℝ)
    (r D : ℝ) (z₀ : H) : ℕ → H × H × H
  | 0 => (z₀, 0, z₀)
  | k + 1 =>
    let p := lineSearchSEGTriple F G α L ρ r D z₀ k
    let zTilde := α k • p.2.2 + (1 - α k) • p.1
    let zHalf := zTilde - ((1 - α k) * (1 / L k + 2 * ρ k)) • (F p.1 + p.2.1)
    let arg := zTilde - (1 / L k) • F zHalf - ((1 - α k) * (2 * ρ k)) • (F p.1 + p.2.1)
    let zNext := resolvent G (1 / L k) arg
    let gNext := L k • (arg - zNext)
    let uNext := p.2.2 - ((D / r) * (1 / (2 * L k) + ρ k)) • (F zNext + gNext)
    (zNext, gNext, uNext)

/-- Main iterate `z_k` of line-search SEG+ (`al:linesearchseg+` with `resolvent G (L k)⁻¹`). -/
noncomputable def lineSearchSEGZ (F : H → H) (G : H → Set H) (α L ρ : ℕ → ℝ) (r D : ℝ)
    (z₀ : H) (k : ℕ) : H :=
  (lineSearchSEGTriple F G α L ρ r D z₀ k).1

/-- Dual iterate `\tilde{G}_k` of line-search SEG+ (`al:linesearchseg+`). -/
noncomputable def lineSearchSEGGtilde (F : H → H) (G : H → Set H) (α L ρ : ℕ → ℝ) (r D : ℝ)
    (z₀ : H) (k : ℕ) : H :=
  (lineSearchSEGTriple F G α L ρ r D z₀ k).2.1

/-- Momentum iterate `u_k` of line-search SEG+ (`al:linesearchseg+`). -/
noncomputable def lineSearchSEGU (F : H → H) (G : H → Set H) (α L ρ : ℕ → ℝ) (r D : ℝ)
    (z₀ : H) (k : ℕ) : H :=
  (lineSearchSEGTriple F G α L ρ r D z₀ k).2.2

/-- Extrapolation anchor `\tilde{z}_{k+1}` of line-search SEG+ (`al:linesearchseg+`). -/
noncomputable def lineSearchSEGZTilde (F : H → H) (G : H → Set H) (α L ρ : ℕ → ℝ) (r D : ℝ)
    (z₀ : H) (k : ℕ) : H :=
  α k • lineSearchSEGU F G α L ρ r D z₀ k + (1 - α k) • lineSearchSEGZ F G α L ρ r D z₀ k

/-- Midpoint iterate `z_{k+1/2}` of line-search SEG+ (`al:linesearchseg+`). -/
noncomputable def lineSearchSEGZHalf (F : H → H) (G : H → Set H) (α L ρ : ℕ → ℝ) (r D : ℝ)
    (z₀ : H) (k : ℕ) : H :=
  lineSearchSEGZTilde F G α L ρ r D z₀ k -
    ((1 - α k) * (1 / L k + 2 * ρ k)) •
      (F (lineSearchSEGZ F G α L ρ r D z₀ k) + lineSearchSEGGtilde F G α L ρ r D z₀ k)

/-- Cumulative step-size sum `\Sigma_k = \sum_{i=0}^{k-1} (\frac{1}{2L_i} + \rho_i)`. -/
noncomputable def lineSearchSEGSum (L ρ : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, (1 / (2 * L i) + ρ i)

/-- Lyapunov function `\mathcal{E}(k)` for line-search SEG+ (`thm:linesearchseg+`). -/
noncomputable def lineSearchSEGLyap (F : H → H) (G : H → Set H) (α L ρ : ℕ → ℝ) (r D : ℝ)
    (z₀ z_star : H) (k : ℕ) : ℝ :=
  D * ((lineSearchSEGSum L ρ k) ^ 2 - r * ρ (k - 1) * lineSearchSEGSum L ρ k) *
      ‖F (lineSearchSEGZ F G α L ρ r D z₀ k) + lineSearchSEGGtilde F G α L ρ r D z₀ k‖ ^ 2 +
    D * r * lineSearchSEGSum L ρ k *
      ⟪F (lineSearchSEGZ F G α L ρ r D z₀ k) + lineSearchSEGGtilde F G α L ρ r D z₀ k,
        lineSearchSEGZ F G α L ρ r D z₀ k - lineSearchSEGU F G α L ρ r D z₀ k⟫_ℝ +
    ((r ^ 3 - r ^ 2) / 2) * ‖lineSearchSEGU F G α L ρ r D z₀ k - z_star‖ ^ 2

theorem lineSearchSEGZTilde_def (F : H → H) (G : H → Set H) (α L ρ : ℕ → ℝ) (r D : ℝ)
    (z₀ : H) (k : ℕ) :
    lineSearchSEGZTilde F G α L ρ r D z₀ k =
      α k • lineSearchSEGU F G α L ρ r D z₀ k + (1 - α k) • lineSearchSEGZ F G α L ρ r D z₀ k :=
  (rfl)

theorem lineSearchSEGZHalf_def (F : H → H) (G : H → Set H) (α L ρ : ℕ → ℝ) (r D : ℝ)
    (z₀ : H) (k : ℕ) :
    lineSearchSEGZHalf F G α L ρ r D z₀ k =
      lineSearchSEGZTilde F G α L ρ r D z₀ k -
        ((1 - α k) * (1 / L k + 2 * ρ k)) •
          (F (lineSearchSEGZ F G α L ρ r D z₀ k) + lineSearchSEGGtilde F G α L ρ r D z₀ k) :=
  (rfl)

theorem lineSearchSEGSum_def (L ρ : ℕ → ℝ) (k : ℕ) :
    lineSearchSEGSum L ρ k = ∑ i ∈ Finset.range k, (1 / (2 * L i) + ρ i) := (rfl)

theorem lineSearchSEGLyap_def (F : H → H) (G : H → Set H) (α L ρ : ℕ → ℝ) (r D : ℝ)
    (z₀ z_star : H) (k : ℕ) :
    lineSearchSEGLyap F G α L ρ r D z₀ z_star k =
      D * ((lineSearchSEGSum L ρ k) ^ 2 - r * ρ (k - 1) * lineSearchSEGSum L ρ k) *
          ‖F (lineSearchSEGZ F G α L ρ r D z₀ k) +
            lineSearchSEGGtilde F G α L ρ r D z₀ k‖ ^ 2 +
        D * r * lineSearchSEGSum L ρ k *
          ⟪F (lineSearchSEGZ F G α L ρ r D z₀ k) + lineSearchSEGGtilde F G α L ρ r D z₀ k,
            lineSearchSEGZ F G α L ρ r D z₀ k - lineSearchSEGU F G α L ρ r D z₀ k⟫_ℝ +
        ((r ^ 3 - r ^ 2) / 2) * ‖lineSearchSEGU F G α L ρ r D z₀ k - z_star‖ ^ 2 := (rfl)

@[simp]
theorem lineSearchSEGZ_zero (F : H → H) (G : H → Set H) (α L ρ : ℕ → ℝ) (r D : ℝ) (z₀ : H) :
    lineSearchSEGZ F G α L ρ r D z₀ 0 = z₀ := (rfl)

@[simp]
theorem lineSearchSEGGtilde_zero (F : H → H) (G : H → Set H) (α L ρ : ℕ → ℝ) (r D : ℝ) (z₀ : H) :
    lineSearchSEGGtilde F G α L ρ r D z₀ 0 = 0 := (rfl)

@[simp]
theorem lineSearchSEGU_zero (F : H → H) (G : H → Set H) (α L ρ : ℕ → ℝ) (r D : ℝ) (z₀ : H) :
    lineSearchSEGU F G α L ρ r D z₀ 0 = z₀ := (rfl)

@[simp]
theorem lineSearchSEGSum_zero (L ρ : ℕ → ℝ) : lineSearchSEGSum L ρ 0 = 0 := by
  simp [lineSearchSEGSum_def]

@[simp]
theorem lineSearchSEGSum_succ (L ρ : ℕ → ℝ) (k : ℕ) :
    lineSearchSEGSum L ρ (k + 1) = lineSearchSEGSum L ρ k + (1 / (2 * L k) + ρ k) := by
  simp [lineSearchSEGSum_def, Finset.sum_range_succ]

@[simp]
theorem lineSearchSEGLyap_zero (F : H → H) (G : H → Set H) (α L ρ : ℕ → ℝ) (r D : ℝ)
    (z₀ z_star : H) :
    lineSearchSEGLyap F G α L ρ r D z₀ z_star 0 = ((r ^ 3 - r ^ 2) / 2) * ‖z₀ - z_star‖ ^ 2 := by
  simp [lineSearchSEGLyap_def]

theorem lineSearchSEGZ_succ (F : H → H) (G : H → Set H) (α L ρ : ℕ → ℝ) (r D : ℝ)
    (z₀ : H) (k : ℕ) :
    lineSearchSEGZ F G α L ρ r D z₀ (k + 1) =
      resolvent G (1 / L k)
        (lineSearchSEGZTilde F G α L ρ r D z₀ k -
          (1 / L k) • F (lineSearchSEGZHalf F G α L ρ r D z₀ k) -
          ((1 - α k) * (2 * ρ k)) •
            (F (lineSearchSEGZ F G α L ρ r D z₀ k) + lineSearchSEGGtilde F G α L ρ r D z₀ k)) :=
  (rfl)

theorem lineSearchSEGGtilde_succ (F : H → H) (G : H → Set H) (α L ρ : ℕ → ℝ) (r D : ℝ)
    (z₀ : H) (k : ℕ) :
    lineSearchSEGGtilde F G α L ρ r D z₀ (k + 1) =
      L k •
        (lineSearchSEGZTilde F G α L ρ r D z₀ k - lineSearchSEGZ F G α L ρ r D z₀ (k + 1) -
          (1 / L k) • F (lineSearchSEGZHalf F G α L ρ r D z₀ k) -
          ((1 - α k) * (2 * ρ k)) •
            (F (lineSearchSEGZ F G α L ρ r D z₀ k) + lineSearchSEGGtilde F G α L ρ r D z₀ k)) := by
  change L k • ((lineSearchSEGZTilde F G α L ρ r D z₀ k -
    (1 / L k) • F (lineSearchSEGZHalf F G α L ρ r D z₀ k) -
    ((1 - α k) * (2 * ρ k)) •
      (F (lineSearchSEGZ F G α L ρ r D z₀ k) + lineSearchSEGGtilde F G α L ρ r D z₀ k)) -
    lineSearchSEGZ F G α L ρ r D z₀ (k + 1)) = _
  congr 1
  abel

theorem lineSearchSEGU_succ (F : H → H) (G : H → Set H) (α L ρ : ℕ → ℝ) (r D : ℝ)
    (z₀ : H) (k : ℕ) :
    lineSearchSEGU F G α L ρ r D z₀ (k + 1) =
      lineSearchSEGU F G α L ρ r D z₀ k -
        ((D / r) * (1 / (2 * L k) + ρ k)) •
          (F (lineSearchSEGZ F G α L ρ r D z₀ (k + 1)) +
            lineSearchSEGGtilde F G α L ρ r D z₀ (k + 1)) := (rfl)

theorem lineSearchSEGGtilde_mem_succ [CompleteSpace H] {F : H → H} {G : H → Set H}
    (hG : IsMaximalMonotone G) (α : ℕ → ℝ) {L : ℕ → ℝ} (hL : ∀ k, 0 < L k) (ρ : ℕ → ℝ)
    (r D : ℝ) (z₀ : H) (k : ℕ) :
    lineSearchSEGGtilde F G α L ρ r D z₀ (k + 1) ∈
      G (lineSearchSEGZ F G α L ρ r D z₀ (k + 1)) := by
  have h1 := hG.sub_resolvent_mem (one_div_pos.mpr (hL k))
    (lineSearchSEGZTilde F G α L ρ r D z₀ k -
      (1 / L k) • F (lineSearchSEGZHalf F G α L ρ r D z₀ k) -
      ((1 - α k) * (2 * ρ k)) •
        (F (lineSearchSEGZ F G α L ρ r D z₀ k) + lineSearchSEGGtilde F G α L ρ r D z₀ k))
  have hinv : (1 / L k)⁻¹ = L k := by simp
  rw [hinv] at h1
  rw [lineSearchSEGGtilde_succ, lineSearchSEGZ_succ]
  convert h1 using 2
  abel

theorem lineSearchSEGTildeT_mem_succ [CompleteSpace H] {F : H → H} {G : H → Set H}
    (hG : IsMaximalMonotone G) (α : ℕ → ℝ) {L : ℕ → ℝ} (hL : ∀ k, 0 < L k) (ρ : ℕ → ℝ)
    (r D : ℝ) (z₀ : H) (k : ℕ) :
    F (lineSearchSEGZ F G α L ρ r D z₀ (k + 1)) + lineSearchSEGGtilde F G α L ρ r D z₀ (k + 1) ∈
      opAdd (ofFun F) G (lineSearchSEGZ F G α L ρ r D z₀ (k + 1)) :=
  ⟨F _, rfl, _, lineSearchSEGGtilde_mem_succ hG α hL ρ r D z₀ k, rfl⟩

private noncomputable def lineSearchSPEGTriple (F : H → H) (C : Set H) (α L : ℕ → ℝ) (r D : ℝ)
    (z₀ : H) : ℕ → H × H × H
  | 0 => (z₀, 0, z₀)
  | k + 1 =>
    let p := lineSearchSPEGTriple F C α L r D z₀ k
    let zTilde := (1 - α k) • p.1 + α k • p.2.2
    let zHalf := nearestPointProj C (zTilde - ((1 - α k) * (1 / L k)) • F p.1)
    let zNext := nearestPointProj C (zTilde - (1 / L k) • F zHalf)
    let cNext := L k • (zTilde - zNext) - F zHalf
    let uNext := p.2.2 - (D / (2 * r * L k)) • (F zNext + cNext)
    (zNext, cNext, uNext)

/-- Main iterate `z_k` of line-search SPEG+ (`coro:linesearchspeg+`). -/
noncomputable def lineSearchSPEGZ (F : H → H) (C : Set H) (α L : ℕ → ℝ) (r D : ℝ)
    (z₀ : H) (k : ℕ) : H :=
  (lineSearchSPEGTriple F C α L r D z₀ k).1

/-- Normal-cone iterate `\tilde{C}_k` of line-search SPEG+ (`coro:linesearchspeg+`). -/
noncomputable def lineSearchSPEGCTilde (F : H → H) (C : Set H) (α L : ℕ → ℝ) (r D : ℝ)
    (z₀ : H) (k : ℕ) : H :=
  (lineSearchSPEGTriple F C α L r D z₀ k).2.1

/-- Momentum iterate `u_k` of line-search SPEG+ (`coro:linesearchspeg+`). -/
noncomputable def lineSearchSPEGU (F : H → H) (C : Set H) (α L : ℕ → ℝ) (r D : ℝ)
    (z₀ : H) (k : ℕ) : H :=
  (lineSearchSPEGTriple F C α L r D z₀ k).2.2

/-- Extrapolation anchor `\tilde{z}_{k+1}` of line-search SPEG+ (`coro:linesearchspeg+`). -/
noncomputable def lineSearchSPEGZTilde (F : H → H) (C : Set H) (α L : ℕ → ℝ) (r D : ℝ)
    (z₀ : H) (k : ℕ) : H :=
  (1 - α k) • lineSearchSPEGZ F C α L r D z₀ k + α k • lineSearchSPEGU F C α L r D z₀ k

/-- Midpoint iterate `z_{k+1/2}` of line-search SPEG+ (`coro:linesearchspeg+`). -/
noncomputable def lineSearchSPEGZHalf (F : H → H) (C : Set H) (α L : ℕ → ℝ) (r D : ℝ)
    (z₀ : H) (k : ℕ) : H :=
  nearestPointProj C
    (lineSearchSPEGZTilde F C α L r D z₀ k -
      ((1 - α k) * (1 / L k)) • F (lineSearchSPEGZ F C α L r D z₀ k))

/-- Midpoint normal-cone element `\tilde{C}_{k+1/2}` of line-search SPEG+. -/
noncomputable def lineSearchSPEGCHalfTilde (F : H → H) (C : Set H) (α L : ℕ → ℝ) (r D : ℝ)
    (z₀ : H) (k : ℕ) : H :=
  L k • (lineSearchSPEGZTilde F C α L r D z₀ k -
    ((1 - α k) * (1 / L k)) • F (lineSearchSPEGZ F C α L r D z₀ k) -
    lineSearchSPEGZHalf F C α L r D z₀ k)

theorem lineSearchSPEGZTilde_def (F : H → H) (C : Set H) (α L : ℕ → ℝ) (r D : ℝ)
    (z₀ : H) (k : ℕ) :
    lineSearchSPEGZTilde F C α L r D z₀ k =
      (1 - α k) • lineSearchSPEGZ F C α L r D z₀ k + α k • lineSearchSPEGU F C α L r D z₀ k :=
  (rfl)

theorem lineSearchSPEGZHalf_def (F : H → H) (C : Set H) (α L : ℕ → ℝ) (r D : ℝ)
    (z₀ : H) (k : ℕ) :
    lineSearchSPEGZHalf F C α L r D z₀ k =
      nearestPointProj C
        (lineSearchSPEGZTilde F C α L r D z₀ k -
          ((1 - α k) * (1 / L k)) • F (lineSearchSPEGZ F C α L r D z₀ k)) := (rfl)

theorem lineSearchSPEGCHalfTilde_def (F : H → H) (C : Set H) (α L : ℕ → ℝ) (r D : ℝ)
    (z₀ : H) (k : ℕ) :
    lineSearchSPEGCHalfTilde F C α L r D z₀ k =
      L k • (lineSearchSPEGZTilde F C α L r D z₀ k -
        ((1 - α k) * (1 / L k)) • F (lineSearchSPEGZ F C α L r D z₀ k) -
        lineSearchSPEGZHalf F C α L r D z₀ k) := (rfl)

@[simp]
theorem lineSearchSPEGZ_zero (F : H → H) (C : Set H) (α L : ℕ → ℝ) (r D : ℝ) (z₀ : H) :
    lineSearchSPEGZ F C α L r D z₀ 0 = z₀ := (rfl)

@[simp]
theorem lineSearchSPEGCTilde_zero (F : H → H) (C : Set H) (α L : ℕ → ℝ) (r D : ℝ) (z₀ : H) :
    lineSearchSPEGCTilde F C α L r D z₀ 0 = 0 := (rfl)

@[simp]
theorem lineSearchSPEGU_zero (F : H → H) (C : Set H) (α L : ℕ → ℝ) (r D : ℝ) (z₀ : H) :
    lineSearchSPEGU F C α L r D z₀ 0 = z₀ := (rfl)

theorem lineSearchSPEGZ_succ (F : H → H) (C : Set H) (α L : ℕ → ℝ) (r D : ℝ)
    (z₀ : H) (k : ℕ) :
    lineSearchSPEGZ F C α L r D z₀ (k + 1) =
      nearestPointProj C
        (lineSearchSPEGZTilde F C α L r D z₀ k -
          (1 / L k) • F (lineSearchSPEGZHalf F C α L r D z₀ k)) := (rfl)

theorem lineSearchSPEGCTilde_succ (F : H → H) (C : Set H) (α L : ℕ → ℝ) (r D : ℝ)
    (z₀ : H) (k : ℕ) :
    lineSearchSPEGCTilde F C α L r D z₀ (k + 1) =
      L k • (lineSearchSPEGZTilde F C α L r D z₀ k - lineSearchSPEGZ F C α L r D z₀ (k + 1)) -
        F (lineSearchSPEGZHalf F C α L r D z₀ k) := (rfl)

theorem lineSearchSPEGU_succ (F : H → H) (C : Set H) (α L : ℕ → ℝ) (r D : ℝ)
    (z₀ : H) (k : ℕ) :
    lineSearchSPEGU F C α L r D z₀ (k + 1) =
      lineSearchSPEGU F C α L r D z₀ k -
        (D / (2 * r * L k)) •
          (F (lineSearchSPEGZ F C α L r D z₀ (k + 1)) +
            lineSearchSPEGCTilde F C α L r D z₀ (k + 1)) := (rfl)

theorem lineSearchSPEGZ_mem_succ [CompleteSpace H] {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (F : H → H) (α L : ℕ → ℝ) (r D : ℝ)
    (z₀ : H) (k : ℕ) :
    lineSearchSPEGZ F C α L r D z₀ (k + 1) ∈ C := by
  refine nearestPointProj_mem_of_mem_unpSet ?_
  rw [unpSet_eq_univ_of_isClosed_convex hC_ne hC_closed hC_conv]
  trivial

theorem lineSearchSPEGZHalf_mem [CompleteSpace H] {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (F : H → H) (α L : ℕ → ℝ) (r D : ℝ)
    (z₀ : H) (k : ℕ) :
    lineSearchSPEGZHalf F C α L r D z₀ k ∈ C := by
  refine nearestPointProj_mem_of_mem_unpSet ?_
  rw [unpSet_eq_univ_of_isClosed_convex hC_ne hC_closed hC_conv]
  trivial

theorem lineSearchSPEGCTilde_mem_succ [CompleteSpace H] {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (F : H → H) (α : ℕ → ℝ) {L : ℕ → ℝ}
    (hL : ∀ k, 0 < L k) (r D : ℝ) (z₀ : H) (k : ℕ) :
    lineSearchSPEGCTilde F C α L r D z₀ (k + 1) ∈
      convexNormalCone C (lineSearchSPEGZ F C α L r D z₀ (k + 1)) := by
  have hmem := sub_mem_convexNormalCone_of_nearestPointProj hC_ne hC_closed hC_conv
    (lineSearchSPEGZTilde F C α L r D z₀ k -
      (1 / L k) • F (lineSearchSPEGZHalf F C α L r D z₀ k))
  have hsmul := smul_mem_convexNormalCone (hL k).le hmem
  have hLk : L k ≠ 0 := (hL k).ne'
  have heq :
      L k • ((lineSearchSPEGZTilde F C α L r D z₀ k -
          (1 / L k) • F (lineSearchSPEGZHalf F C α L r D z₀ k)) -
        lineSearchSPEGZ F C α L r D z₀ (k + 1)) =
      lineSearchSPEGCTilde F C α L r D z₀ (k + 1) := by
    rw [lineSearchSPEGCTilde_succ, smul_sub, smul_sub, smul_smul, mul_one_div_cancel hLk, one_smul]
    module
  rw [lineSearchSPEGZ_succ] at heq
  rwa [← heq]

theorem lineSearchSPEGCHalfTilde_mem [CompleteSpace H] {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (F : H → H) (α : ℕ → ℝ) {L : ℕ → ℝ}
    (hL : ∀ k, 0 < L k) (r D : ℝ) (z₀ : H) (k : ℕ) :
    lineSearchSPEGCHalfTilde F C α L r D z₀ k ∈
      convexNormalCone C (lineSearchSPEGZHalf F C α L r D z₀ k) := by
  rw [lineSearchSPEGCHalfTilde_def, lineSearchSPEGZHalf_def]
  exact smul_mem_convexNormalCone (hL k).le
    (sub_mem_convexNormalCone_of_nearestPointProj hC_ne hC_closed hC_conv _)

theorem lineSearchSPEGTildeT_mem_succ [CompleteSpace H] {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (F : H → H) (α : ℕ → ℝ) {L : ℕ → ℝ}
    (hL : ∀ k, 0 < L k) (r D : ℝ) (z₀ : H) (k : ℕ) :
    F (lineSearchSPEGZ F C α L r D z₀ (k + 1)) +
        lineSearchSPEGCTilde F C α L r D z₀ (k + 1) ∈
      opAdd (ofFun F) (convexNormalCone C) (lineSearchSPEGZ F C α L r D z₀ (k + 1)) :=
  ⟨F _, rfl, _, lineSearchSPEGCTilde_mem_succ hC_ne hC_closed hC_conv F α hL r D z₀ k, rfl⟩

end LineSearch

/-! ## General SEG (Eq. (9) `eq:seg`), Varying (`al:segvary`), and Constant (`al:segconstant`) -/

section SEG

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private def segPair (F : H → H) (α β C : ℕ → ℝ) (z₀ : H) : ℕ → H × H
  | 0 => (z₀, z₀)
  | k + 1 =>
    let p := segPair F α β C z₀ k
    let zTilde := (1 - α k) • p.1 + α k • p.2
    let zHalf := zTilde - β k • F p.1
    let zNext := zTilde - β k • F zHalf
    let uNext := p.2 - C k • F zNext
    (zNext, uNext)

/-- Main iterate `z_k` of general SEG (Eq. (9) `eq:seg`). -/
def segZ (F : H → H) (α β C : ℕ → ℝ) (z₀ : H) (k : ℕ) : H :=
  (segPair F α β C z₀ k).1

/-- Momentum iterate `u_k` of general SEG (Eq. (9) `eq:seg`). -/
def segU (F : H → H) (α β C : ℕ → ℝ) (z₀ : H) (k : ℕ) : H :=
  (segPair F α β C z₀ k).2

/-- Extrapolation anchor `\tilde{z}_{k+1}` of general SEG (Eq. (9) `eq:seg`). -/
def segZTilde (F : H → H) (α β C : ℕ → ℝ) (z₀ : H) (k : ℕ) : H :=
  (1 - α k) • segZ F α β C z₀ k + α k • segU F α β C z₀ k

/-- Midpoint iterate `z_{k+1/2}` of general SEG (Eq. (9) `eq:seg`). -/
def segZHalf (F : H → H) (α β C : ℕ → ℝ) (z₀ : H) (k : ℕ) : H :=
  segZTilde F α β C z₀ k - β k • F (segZ F α β C z₀ k)

/-- Lyapunov function `\mathcal{E}(k)` for general SEG (Eq. (40) `eq:lyapunovseg`). -/
noncomputable def segLyap (F : H → H) (α β C : ℕ → ℝ) (z₀ : H) (A B : ℕ → ℝ) (k : ℕ) : ℝ :=
  (A k / 2) * ‖F (segZ F α β C z₀ k)‖ ^ 2 +
    B k * ⟪F (segZ F α β C z₀ k), segZ F α β C z₀ k - segU F α β C z₀ k⟫_ℝ

theorem segZTilde_def (F : H → H) (α β C : ℕ → ℝ) (z₀ : H) (k : ℕ) :
    segZTilde F α β C z₀ k = (1 - α k) • segZ F α β C z₀ k + α k • segU F α β C z₀ k := (rfl)

theorem segZHalf_def (F : H → H) (α β C : ℕ → ℝ) (z₀ : H) (k : ℕ) :
    segZHalf F α β C z₀ k = segZTilde F α β C z₀ k - β k • F (segZ F α β C z₀ k) := (rfl)

theorem segLyap_def (F : H → H) (α β C : ℕ → ℝ) (z₀ : H) (A B : ℕ → ℝ) (k : ℕ) :
    segLyap F α β C z₀ A B k =
      (A k / 2) * ‖F (segZ F α β C z₀ k)‖ ^ 2 +
        B k * ⟪F (segZ F α β C z₀ k), segZ F α β C z₀ k - segU F α β C z₀ k⟫_ℝ := (rfl)

@[simp]
theorem segZ_zero (F : H → H) (α β C : ℕ → ℝ) (z₀ : H) :
    segZ F α β C z₀ 0 = z₀ := (rfl)

@[simp]
theorem segU_zero (F : H → H) (α β C : ℕ → ℝ) (z₀ : H) :
    segU F α β C z₀ 0 = z₀ := (rfl)

@[simp]
theorem segLyap_zero (F : H → H) (α β C : ℕ → ℝ) (z₀ : H) (A B : ℕ → ℝ) :
    segLyap F α β C z₀ A B 0 = (A 0 / 2) * ‖F z₀‖ ^ 2 := by
  simp [segLyap_def]

theorem segZ_succ (F : H → H) (α β C : ℕ → ℝ) (z₀ : H) (k : ℕ) :
    segZ F α β C z₀ (k + 1) = segZTilde F α β C z₀ k - β k • F (segZHalf F α β C z₀ k) := (rfl)

theorem segU_succ (F : H → H) (α β C : ℕ → ℝ) (z₀ : H) (k : ℕ) :
    segU F α β C z₀ (k + 1) = segU F α β C z₀ k - C k • F (segZ F α β C z₀ (k + 1)) := (rfl)

/-- Step-size sequence `β_k` of SEG with varying step-size (`al:segvary`). -/
noncomputable def segVaryBeta (L r D β₀ : ℝ) : ℕ → ℝ
  | 0 => β₀
  | k + 1 =>
    let b := segVaryBeta L r D β₀ k
    b - (1 + D) * (L ^ 2 * b ^ 3 / ((((k : ℝ) + r) ^ 2 - 1) * (1 - L ^ 2 * b ^ 2)))

@[simp]
theorem segVaryBeta_zero (L r D β₀ : ℝ) : segVaryBeta L r D β₀ 0 = β₀ := (rfl)

theorem segVaryBeta_succ (L r D β₀ : ℝ) (k : ℕ) :
    segVaryBeta L r D β₀ (k + 1) =
      segVaryBeta L r D β₀ k -
        (1 + D) * (L ^ 2 * (segVaryBeta L r D β₀ k) ^ 3 /
          ((((k : ℝ) + r) ^ 2 - 1) * (1 - L ^ 2 * (segVaryBeta L r D β₀ k) ^ 2))) := (rfl)

/-- Momentum step-size sequence `C_k` of SEG with varying step-size (`al:segvary`). -/
noncomputable def segVaryC (L r D β₀ : ℝ) (k : ℕ) : ℝ :=
  D * (L ^ 2 * (segVaryBeta L r D β₀ k) ^ 3 / (2 * ((k : ℝ) + r - 1) *
    (1 - L ^ 2 * (segVaryBeta L r D β₀ k) ^ 2)))

theorem segVaryC_def (L r D β₀ : ℝ) (k : ℕ) :
    segVaryC L r D β₀ k =
      D * (L ^ 2 * (segVaryBeta L r D β₀ k) ^ 3 / (2 * ((k : ℝ) + r - 1) *
        (1 - L ^ 2 * (segVaryBeta L r D β₀ k) ^ 2))) := (rfl)

/-- Main iterate `z_k` of SEG with varying step-size (`al:segvary`). -/
noncomputable def segVaryZ (F : H → H) (L r D β₀ : ℝ) (z₀ : H) (k : ℕ) : H :=
  segZ F (fun i ↦ 1 / ((i : ℝ) + r)) (segVaryBeta L r D β₀) (segVaryC L r D β₀) z₀ k

/-- Momentum iterate `u_k` of SEG with varying step-size (`al:segvary`). -/
noncomputable def segVaryU (F : H → H) (L r D β₀ : ℝ) (z₀ : H) (k : ℕ) : H :=
  segU F (fun i ↦ 1 / ((i : ℝ) + r)) (segVaryBeta L r D β₀) (segVaryC L r D β₀) z₀ k

theorem segVaryZ_def (F : H → H) (L r D β₀ : ℝ) (z₀ : H) (k : ℕ) :
    segVaryZ F L r D β₀ z₀ k =
      segZ F (fun i ↦ 1 / ((i : ℝ) + r)) (segVaryBeta L r D β₀) (segVaryC L r D β₀) z₀ k :=
  (rfl)

theorem segVaryU_def (F : H → H) (L r D β₀ : ℝ) (z₀ : H) (k : ℕ) :
    segVaryU F L r D β₀ z₀ k =
      segU F (fun i ↦ 1 / ((i : ℝ) + r)) (segVaryBeta L r D β₀) (segVaryC L r D β₀) z₀ k :=
  (rfl)

/-- Momentum step-size sequence `C_k` of SEG with constant step-size (`al:segconstant`). -/
noncomputable def segConstC (L r β : ℝ) (k : ℕ) : ℝ :=
  -(L ^ 2 * β ^ 3 / (2 * ((k : ℝ) + r - 1) * (1 - L ^ 2 * β ^ 2)))

theorem segConstC_def (L r β : ℝ) (k : ℕ) :
    segConstC L r β k = -(L ^ 2 * β ^ 3 / (2 * ((k : ℝ) + r - 1) * (1 - L ^ 2 * β ^ 2))) :=
  (rfl)

/-- Main iterate `z_k` of SEG with constant step-size (`al:segconstant`). -/
noncomputable def segConstZ (F : H → H) (L r β : ℝ) (z₀ : H) (k : ℕ) : H :=
  segZ F (fun i ↦ 1 / ((i : ℝ) + r)) (fun _ ↦ β) (segConstC L r β) z₀ k

/-- Momentum iterate `u_k` of SEG with constant step-size (`al:segconstant`). -/
noncomputable def segConstU (F : H → H) (L r β : ℝ) (z₀ : H) (k : ℕ) : H :=
  segU F (fun i ↦ 1 / ((i : ℝ) + r)) (fun _ ↦ β) (segConstC L r β) z₀ k

theorem segConstZ_def (F : H → H) (L r β : ℝ) (z₀ : H) (k : ℕ) :
    segConstZ F L r β z₀ k =
      segZ F (fun i ↦ 1 / ((i : ℝ) + r)) (fun _ ↦ β) (segConstC L r β) z₀ k := (rfl)

theorem segConstU_def (F : H → H) (L r β : ℝ) (z₀ : H) (k : ℕ) :
    segConstU F L r β z₀ k =
      segU F (fun i ↦ 1 / ((i : ℝ) + r)) (fun _ ↦ β) (segConstC L r β) z₀ k := (rfl)

end SEG

/-! ## Stochastic SEG+ (Eqs. (50a)–(50d) `eq:ssega`–`eq:ssegd`, `al:sseg`) -/

section StochasticSEG

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private def ssegPair (F : H → H) (α β C : ℕ → ℝ) (ζ ζHalf ζFull : ℕ → H) (z₀ : H) : ℕ → H × H
  | 0 => (z₀, z₀)
  | k + 1 =>
    let p := ssegPair F α β C ζ ζHalf ζFull z₀ k
    let zTilde := (1 - α k) • p.1 + α k • p.2
    let zHalf := zTilde - ((1 - α k) * β k) • (F p.1 + ζ k)
    let zNext := zTilde - β k • (F zHalf + ζHalf k)
    let uNext := p.2 - C k • (F zNext + ζFull k)
    (zNext, uNext)

/-- Main iterate `z_k` of stochastic SEG+ (Eqs. (50a)–(50d) `eq:ssega`–`eq:ssegd`). -/
def ssegZ (F : H → H) (α β C : ℕ → ℝ) (ζ ζHalf ζFull : ℕ → H) (z₀ : H) (k : ℕ) : H :=
  (ssegPair F α β C ζ ζHalf ζFull z₀ k).1

/-- Momentum iterate `u_k` of stochastic SEG+ (Eqs. (50a)–(50d) `eq:ssega`–`eq:ssegd`). -/
def ssegU (F : H → H) (α β C : ℕ → ℝ) (ζ ζHalf ζFull : ℕ → H) (z₀ : H) (k : ℕ) : H :=
  (ssegPair F α β C ζ ζHalf ζFull z₀ k).2

/-- Extrapolation anchor `\tilde{z}_{k+1}` of stochastic SEG+. -/
def ssegZTilde (F : H → H) (α β C : ℕ → ℝ) (ζ ζHalf ζFull : ℕ → H) (z₀ : H) (k : ℕ) : H :=
  (1 - α k) • ssegZ F α β C ζ ζHalf ζFull z₀ k + α k • ssegU F α β C ζ ζHalf ζFull z₀ k

/-- Midpoint iterate `z_{k+1/2}` of stochastic SEG+. -/
def ssegZHalf (F : H → H) (α β C : ℕ → ℝ) (ζ ζHalf ζFull : ℕ → H) (z₀ : H) (k : ℕ) : H :=
  ssegZTilde F α β C ζ ζHalf ζFull z₀ k -
    ((1 - α k) * β k) • (F (ssegZ F α β C ζ ζHalf ζFull z₀ k) + ζ k)

/-- Lyapunov function `\mathcal{E}(k)` for stochastic SEG+ (`Manuscript.tex:1413`). -/
noncomputable def ssegLyap (F : H → H) (α β C : ℕ → ℝ) (ζ ζHalf ζFull : ℕ → H) (z₀ : H)
    (A B : ℕ → ℝ) (z_star : H) (k : ℕ) : ℝ :=
  A k * ‖F (ssegZ F α β C ζ ζHalf ζFull z₀ k)‖ ^ 2 +
    B k * ⟪F (ssegZ F α β C ζ ζHalf ζFull z₀ k),
      ssegZ F α β C ζ ζHalf ζFull z₀ k - ssegU F α β C ζ ζHalf ζFull z₀ k⟫_ℝ +
    ((B k - (1 - α k) * B (k + 1)) / (2 * (1 - α k) * C k)) *
      ‖ssegU F α β C ζ ζHalf ζFull z₀ k - z_star‖ ^ 2

theorem ssegZTilde_def (F : H → H) (α β C : ℕ → ℝ) (ζ ζHalf ζFull : ℕ → H) (z₀ : H) (k : ℕ) :
    ssegZTilde F α β C ζ ζHalf ζFull z₀ k =
      (1 - α k) • ssegZ F α β C ζ ζHalf ζFull z₀ k +
        α k • ssegU F α β C ζ ζHalf ζFull z₀ k := (rfl)

theorem ssegZHalf_def (F : H → H) (α β C : ℕ → ℝ) (ζ ζHalf ζFull : ℕ → H) (z₀ : H) (k : ℕ) :
    ssegZHalf F α β C ζ ζHalf ζFull z₀ k =
      ssegZTilde F α β C ζ ζHalf ζFull z₀ k -
        ((1 - α k) * β k) • (F (ssegZ F α β C ζ ζHalf ζFull z₀ k) + ζ k) := (rfl)

theorem ssegLyap_def (F : H → H) (α β C : ℕ → ℝ) (ζ ζHalf ζFull : ℕ → H) (z₀ : H)
    (A B : ℕ → ℝ) (z_star : H) (k : ℕ) :
    ssegLyap F α β C ζ ζHalf ζFull z₀ A B z_star k =
      A k * ‖F (ssegZ F α β C ζ ζHalf ζFull z₀ k)‖ ^ 2 +
        B k * ⟪F (ssegZ F α β C ζ ζHalf ζFull z₀ k),
          ssegZ F α β C ζ ζHalf ζFull z₀ k - ssegU F α β C ζ ζHalf ζFull z₀ k⟫_ℝ +
        ((B k - (1 - α k) * B (k + 1)) / (2 * (1 - α k) * C k)) *
          ‖ssegU F α β C ζ ζHalf ζFull z₀ k - z_star‖ ^ 2 := (rfl)

@[simp]
theorem ssegZ_zero (F : H → H) (α β C : ℕ → ℝ) (ζ ζHalf ζFull : ℕ → H) (z₀ : H) :
    ssegZ F α β C ζ ζHalf ζFull z₀ 0 = z₀ := (rfl)

@[simp]
theorem ssegU_zero (F : H → H) (α β C : ℕ → ℝ) (ζ ζHalf ζFull : ℕ → H) (z₀ : H) :
    ssegU F α β C ζ ζHalf ζFull z₀ 0 = z₀ := (rfl)

theorem ssegZ_succ (F : H → H) (α β C : ℕ → ℝ) (ζ ζHalf ζFull : ℕ → H) (z₀ : H) (k : ℕ) :
    ssegZ F α β C ζ ζHalf ζFull z₀ (k + 1) =
      ssegZTilde F α β C ζ ζHalf ζFull z₀ k -
        β k • (F (ssegZHalf F α β C ζ ζHalf ζFull z₀ k) + ζHalf k) := (rfl)

theorem ssegU_succ (F : H → H) (α β C : ℕ → ℝ) (ζ ζHalf ζFull : ℕ → H) (z₀ : H) (k : ℕ) :
    ssegU F α β C ζ ζHalf ζFull z₀ (k + 1) =
      ssegU F α β C ζ ζHalf ζFull z₀ k -
        C k • (F (ssegZ F α β C ζ ζHalf ζFull z₀ (k + 1)) + ζFull k) := (rfl)

/-- Main iterate `z_k` of SSEG+ (`al:sseg`). -/
noncomputable def ssegPlusZ (F : H → H) (L r D : ℝ) (ζ ζHalf ζFull : ℕ → H) (z₀ : H) (k : ℕ) : H :=
  ssegZ F (fun i ↦ r / ((i : ℝ) + r)) (fun _ ↦ 1 / L) (fun _ ↦ D / r) ζ ζHalf ζFull z₀ k

/-- Momentum iterate `u_k` of SSEG+ (`al:sseg`). -/
noncomputable def ssegPlusU (F : H → H) (L r D : ℝ) (ζ ζHalf ζFull : ℕ → H) (z₀ : H) (k : ℕ) : H :=
  ssegU F (fun i ↦ r / ((i : ℝ) + r)) (fun _ ↦ 1 / L) (fun _ ↦ D / r) ζ ζHalf ζFull z₀ k

/-- Extrapolation anchor `\tilde{z}_{k+1}` of SSEG+ (`al:sseg`). -/
noncomputable def ssegPlusZTilde (F : H → H) (L r D : ℝ) (ζ ζHalf ζFull : ℕ → H) (z₀ : H)
    (k : ℕ) : H :=
  ssegZTilde F (fun i ↦ r / ((i : ℝ) + r)) (fun _ ↦ 1 / L) (fun _ ↦ D / r) ζ ζHalf ζFull z₀ k

/-- Midpoint iterate `z_{k+1/2}` of SSEG+ (`al:sseg`). -/
noncomputable def ssegPlusZHalf (F : H → H) (L r D : ℝ) (ζ ζHalf ζFull : ℕ → H) (z₀ : H)
    (k : ℕ) : H :=
  ssegZHalf F (fun i ↦ r / ((i : ℝ) + r)) (fun _ ↦ 1 / L) (fun _ ↦ D / r) ζ ζHalf ζFull z₀ k

/-- Lyapunov function for SSEG+ (`al:sseg`), using constant weight `(r ^ 3 - r ^ 2) / 2` on
`‖u_k - z_star‖ ^ 2` so that `k = 0` avoids `0 / 0` while agreeing with `ssegLyap` for `k ≥ 1`. -/
noncomputable def ssegPlusLyap (F : H → H) (L r D : ℝ) (ζ ζHalf ζFull : ℕ → H) (z₀ z_star : H)
    (k : ℕ) : ℝ :=
  (D * (k : ℝ) ^ 2 / (2 * L)) * ‖F (ssegPlusZ F L r D ζ ζHalf ζFull z₀ k)‖ ^ 2 +
    D * r * (k : ℝ) *
      ⟪F (ssegPlusZ F L r D ζ ζHalf ζFull z₀ k),
        ssegPlusZ F L r D ζ ζHalf ζFull z₀ k - ssegPlusU F L r D ζ ζHalf ζFull z₀ k⟫_ℝ +
    ((r ^ 3 - r ^ 2) / 2) * ‖ssegPlusU F L r D ζ ζHalf ζFull z₀ k - z_star‖ ^ 2

theorem ssegPlusZ_def (F : H → H) (L r D : ℝ) (ζ ζHalf ζFull : ℕ → H) (z₀ : H) (k : ℕ) :
    ssegPlusZ F L r D ζ ζHalf ζFull z₀ k =
      ssegZ F (fun i ↦ r / ((i : ℝ) + r)) (fun _ ↦ 1 / L) (fun _ ↦ D / r) ζ ζHalf ζFull z₀ k :=
  (rfl)

theorem ssegPlusU_def (F : H → H) (L r D : ℝ) (ζ ζHalf ζFull : ℕ → H) (z₀ : H) (k : ℕ) :
    ssegPlusU F L r D ζ ζHalf ζFull z₀ k =
      ssegU F (fun i ↦ r / ((i : ℝ) + r)) (fun _ ↦ 1 / L) (fun _ ↦ D / r) ζ ζHalf ζFull z₀ k :=
  (rfl)

theorem ssegPlusZTilde_def (F : H → H) (L r D : ℝ) (ζ ζHalf ζFull : ℕ → H) (z₀ : H) (k : ℕ) :
    ssegPlusZTilde F L r D ζ ζHalf ζFull z₀ k =
      ssegZTilde F (fun i ↦ r / ((i : ℝ) + r)) (fun _ ↦ 1 / L) (fun _ ↦ D / r)
        ζ ζHalf ζFull z₀ k := (rfl)

theorem ssegPlusZHalf_def (F : H → H) (L r D : ℝ) (ζ ζHalf ζFull : ℕ → H) (z₀ : H) (k : ℕ) :
    ssegPlusZHalf F L r D ζ ζHalf ζFull z₀ k =
      ssegZHalf F (fun i ↦ r / ((i : ℝ) + r)) (fun _ ↦ 1 / L) (fun _ ↦ D / r)
        ζ ζHalf ζFull z₀ k := (rfl)

theorem ssegPlusLyap_def (F : H → H) (L r D : ℝ) (ζ ζHalf ζFull : ℕ → H) (z₀ z_star : H)
    (k : ℕ) :
    ssegPlusLyap F L r D ζ ζHalf ζFull z₀ z_star k =
      (D * (k : ℝ) ^ 2 / (2 * L)) * ‖F (ssegPlusZ F L r D ζ ζHalf ζFull z₀ k)‖ ^ 2 +
        D * r * (k : ℝ) *
          ⟪F (ssegPlusZ F L r D ζ ζHalf ζFull z₀ k),
            ssegPlusZ F L r D ζ ζHalf ζFull z₀ k - ssegPlusU F L r D ζ ζHalf ζFull z₀ k⟫_ℝ +
        ((r ^ 3 - r ^ 2) / 2) * ‖ssegPlusU F L r D ζ ζHalf ζFull z₀ k - z_star‖ ^ 2 := (rfl)

@[simp]
theorem ssegPlusZ_zero (F : H → H) (L r D : ℝ) (ζ ζHalf ζFull : ℕ → H) (z₀ : H) :
    ssegPlusZ F L r D ζ ζHalf ζFull z₀ 0 = z₀ := (rfl)

@[simp]
theorem ssegPlusU_zero (F : H → H) (L r D : ℝ) (ζ ζHalf ζFull : ℕ → H) (z₀ : H) :
    ssegPlusU F L r D ζ ζHalf ζFull z₀ 0 = z₀ := (rfl)

@[simp]
theorem ssegPlusLyap_zero (F : H → H) (L r D : ℝ) (ζ ζHalf ζFull : ℕ → H) (z₀ z_star : H) :
    ssegPlusLyap F L r D ζ ζHalf ζFull z₀ z_star 0 = ((r ^ 3 - r ^ 2) / 2) * ‖z₀ - z_star‖ ^ 2 := by
  simp [ssegPlusLyap_def]

end StochasticSEG

end Papers.arxiv_2406_10793

end
