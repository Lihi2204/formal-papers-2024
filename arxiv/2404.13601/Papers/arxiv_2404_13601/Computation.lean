module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -P. Allouche, J. -Y. Yao, "Opacity
   complexity of automatic sequences. The general case", arXiv:2404.13601 (v1),
   https://arxiv.org/abs/2404.13601. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13601.Minimality

import Mathlib.Data.Fintype.Pi

/-!
# Computation of Prefix Opacity Complexity (`arXiv:2404.13601`)

Prefix opacity $\Omega(\mathscr{A})$, $\Omega(u)$, and $\varpi(u)$ for $Y = \Sigma_k$ and
$\mathbf{d} = \mathbf{d}_{\Sigma_k}$, evaluation $M_k = 1/2$, the finite-word supremum formula,
homogeneous and inhomogeneous paths, states, and automata, graph-theoretic characterizations of
prefix opacity, transparency, and opaqueness, and sequence-level reduction criteria under standard
Lean axioms (`arXiv:2404.13601v1`, Section 3).

## Main declarations

- `Papers.arxiv_2404_13601.prefixOpacity`, `seqPrefixOpacity`, `seqPrefixOpacityComplexity`,
  `IsPrefixTransparentAutomaton`, `IsPrefixOpaqueAutomaton`, `IsPrefixTransparentSeq`,
  `IsPrefixOpaqueSeq`, `prefixOpacity_oneStateAutomaton`, `maxOpacity_infPrefixDist`.
- `Papers.arxiv_2404_13601.finRunOutputDist`, `prefixOpacity_eq_iSup_fin`, `IsHomogeneousPath`,
  `IsInhomogeneousPath`, `longestHomPrefix`, `iInf_prefixDist_eq_inv_two_pow_longestHomPrefix`,
  `isPrefixTransparentAutomaton_iff_forall_isHomogeneousPath`, `shortestInhomogeneousLength`,
  `prefixOpacity_eq_inv_two_pow_shortestInhomogeneousLength`,
  `prefixOpacity_eq_of_shortest_witness`.
- `Papers.arxiv_2404_13601.IsHomogeneousStateOfType`, `IsHomogeneousState`,
  `IsInhomogeneousState`, `IsHomogeneousAutomaton`,
  `exists_exact_output_of_isHomogeneousAutomaton`,
  `IsHomogeneousAutomaton.isPrefixTransparentAutomaton`,
  `isHomogeneousAutomaton_of_isPrefixTransparentAutomaton_of_isStrictlyAccessible`,
  `isPrefixTransparentAutomaton_iff_isHomogeneousAutomaton_of_isStrictlyAccessible`,
  `isPrefixOpaqueAutomaton_iff_exists_step_eq`,
  `seqPrefixOpacity_eq_of_isInternal_isMinimal`,
  `isPrefixOpaqueSeq_iff_exists_ne_eq_of_injective_output`.

## Source correspondence

- Section 3 (p. 6, lines 455–466): `prefixOpacity`, `seqPrefixOpacity`,
  `seqPrefixOpacityComplexity`, `IsPrefixTransparentAutomaton`, `IsPrefixOpaqueAutomaton`,
  `IsPrefixTransparentSeq`, `IsPrefixOpaqueSeq`, `infPrefixDist_bdd_const`,
  `iInf_oneStateAutomaton_eq_half_of_ne`, `prefixOpacity_oneStateAutomaton`,
  `maxOpacity_infPrefixDist`, `isPrefixOpaqueAutomaton_iff_eq_half`,
  `seqPrefixOpacityComplexity_eq_two_mul`, `isPrefixTransparentSeq_iff_complexity_eq_zero`,
  `isPrefixOpaqueSeq_iff_complexity_eq_one`.
- Section 3, Formula (`\label{def}`, p. 6, line 491), Theorem 2 (`\label{thm2}`,
  pp. 6–7, lines 470–535), and Formula (`\label{eq2}`, line 525): `finRunOutputDist`,
  `prefixOpacity_eq_iSup_fin`, `IsHomogeneousPath`, `IsInhomogeneousPath`,
  `isHomogeneousPath_pathFin_iff`, `isHomogeneousPath_pathFin_of_length_le_one`,
  `longestHomPrefix`, `iInf_prefixDist_eq_inv_two_pow_longestHomPrefix`,
  `isPrefixTransparentAutomaton_iff_forall_isHomogeneousPath`, `shortestInhomogeneousLength`,
  `two_le_shortestInhomogeneousLength`, `exists_inhomogeneousPath_of_shortestInhomogeneousLength`,
  `isHomogeneousPath_of_length_lt_shortestInhomogeneousLength`,
  `prefixOpacity_eq_inv_two_pow_shortestInhomogeneousLength`,
  `prefixOpacity_eq_of_shortest_witness`.
- Section 3, Corollaries 1–2 (`\label{cor1}`, p. 7, lines 537–586) and Remark
  (p. 7, lines 590–592): `IsHomogeneousStateOfType`, `IsHomogeneousState`,
  `IsInhomogeneousState`, `IsHomogeneousAutomaton`,
  `exists_exact_output_of_isHomogeneousAutomaton`,
  `IsHomogeneousAutomaton.isPrefixTransparentAutomaton`,
  `isHomogeneousAutomaton_of_isPrefixTransparentAutomaton_of_isStrictlyAccessible`,
  `isPrefixTransparentAutomaton_iff_isHomogeneousAutomaton_of_isStrictlyAccessible`,
  `isPrefixOpaqueAutomaton_iff_exists_step_eq`, `isPrefixOpaqueAutomaton_iff_exists_step_step_eq`,
  `seqPrefixOpacity_eq_intrinsic`, `seqPrefixOpacity_eq_of_isInternal_isMinimal`,
  `seqPrefixOpacityComplexity_eq_of_isInternal_isMinimal`,
  `isPrefixTransparentSeq_iff_of_isInternal_isMinimal`,
  `isPrefixOpaqueSeq_iff_of_isInternal_isMinimal`,
  `isPrefixOpaqueSeq_iff_exists_ne_eq_of_injective_output`,
  `isPrefixOpaqueSeq_iff_exists_ne_eq_of_output_id`.

## Formalization Notes

- Section 3 (p. 7, lines 537–540): the remark "Since $\mathscr{A}$ is supposed to be accessible,
  thus $s$ must have some incident arrows" need not hold for $s = i_0$ when no transition returns
  to $i_0$. Quantifying universally over incident transitions $t(r, \tau) = s$ in
  `IsHomogeneousStateOfType` handles $i_0$ uniformly and preserves `\label{cor1}` verbatim when
  $\Sigma_k$ is nonempty. See `README.md#formalization-notes`.
- Section 3, Remark (p. 7, lines 590–592): the equivalence between opaqueness of $u$ and the
  existence of $\sigma_1 \neq \sigma_2$ in $\Sigma_k$ with $u(\sigma_1) = u(\sigma_1 k + \sigma_2)$
  for a generating finite $k$-automaton without output or with injective output requires the
  automaton to be internal ($t(i_0, 0) = i_0$), formalized via `IsInternal M u` in
  `isPrefixOpaqueSeq_iff_exists_ne_eq_of_injective_output`. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2404_13601

/-! ### Prefix opacity specializations and $M_k = 1 / 2$ -/

variable {k : ℕ} {S Δ : Type*}

/-- Prefix opacity $\Omega(\mathscr{A}) = \Omega_{\mathbf{d}_{\Sigma_k}}(\mathscr{A})$ of `M`. -/
noncomputable def prefixOpacity (M : TauCeti.DFAO (Fin k) S Δ) : ℝ :=
  opacity (Y := Fin k) infPrefixDist M
theorem prefixOpacity_def (M : TauCeti.DFAO (Fin k) S Δ) :
    prefixOpacity M = opacity (Y := Fin k) infPrefixDist M := by rfl
@[simp, grind =] theorem prefixOpacity_mk {Δ' : Type*} (M : TauCeti.DFAO (Fin k) S Δ)
    (o₀ : S → Δ') :
    prefixOpacity (⟨M.step, M.start, o₀⟩ : TauCeti.DFAO (Fin k) S Δ') = prefixOpacity M := by
  simp [prefixOpacity_def]
@[simp, grind =] theorem prefixOpacity_mapOutput {Δ' : Type*} (M : TauCeti.DFAO (Fin k) S Δ)
    (f : Δ → Δ') : prefixOpacity (M.mapOutput f) = prefixOpacity M := by simp [prefixOpacity_def]

/-- Prefix opacity is invariant under $k$-automaton isomorphisms. -/
theorem prefixOpacity_eq_of_automatonIso {S' Δ' : Type*} {M : TauCeti.DFAO (Fin k) S Δ}
    {M' : TauCeti.DFAO (Fin k) S' Δ'} (e : AutomatonIso M M') :
    prefixOpacity M = prefixOpacity M' := by exact opacity_eq_of_automatonIso infPrefixDist e

/-- Prefix opacity $\Omega(u) = \Omega_{\mathbf{d}_{\Sigma_k}}(u)$ of `u : ℕ → Z`. -/
noncomputable def seqPrefixOpacity (k : ℕ) [NeZero k] {Z : Type*} (u : ℕ → Z) : ℝ :=
  sequenceOpacity (k := k) (Y := Fin k) infPrefixDist u
theorem seqPrefixOpacity_def (k : ℕ) [NeZero k] {Z : Type*} (u : ℕ → Z) :
    seqPrefixOpacity k u = sequenceOpacity (k := k) (Y := Fin k) infPrefixDist u := by rfl

/-- Prefix opacity complexity $\varpi(u) = \varpi_{\mathbf{d}_{\Sigma_k}}(u)$ of `u : ℕ → Z`. -/
noncomputable def seqPrefixOpacityComplexity (k : ℕ) [NeZero k] {Z : Type*} (u : ℕ → Z) : ℝ :=
  opacityComplexity (k := k) (Y := Fin k) infPrefixDist u
theorem seqPrefixOpacityComplexity_def (k : ℕ) [NeZero k] {Z : Type*} (u : ℕ → Z) :
    seqPrefixOpacityComplexity k u =
      opacityComplexity (k := k) (Y := Fin k) infPrefixDist u := by rfl

/-- A $k$-automaton `M` is prefix-transparent if $\Omega(M) = 0$. -/
def IsPrefixTransparentAutomaton (M : TauCeti.DFAO (Fin k) S Δ) : Prop :=
  IsTransparentAutomaton (Y := Fin k) infPrefixDist M
@[simp, grind =] theorem isPrefixTransparentAutomaton_iff (M : TauCeti.DFAO (Fin k) S Δ) :
    IsPrefixTransparentAutomaton M ↔ prefixOpacity M = 0 := by
  exact isTransparentAutomaton_iff infPrefixDist M
/-- A $k$-automaton `M` is prefix-opaque if $\Omega(M) = M_k$. -/
def IsPrefixOpaqueAutomaton (M : TauCeti.DFAO (Fin k) S Δ) : Prop :=
  IsOpaqueAutomaton (Y := Fin k) infPrefixDist M
@[simp, grind =] theorem isPrefixOpaqueAutomaton_iff (M : TauCeti.DFAO (Fin k) S Δ) :
    IsPrefixOpaqueAutomaton M ↔ prefixOpacity M = maxOpacity k (infPrefixDist (A := Fin k)) := by
  exact isOpaqueAutomaton_iff infPrefixDist M
/-- A sequence `u : ℕ → Z` is prefix-transparent in base `k` if $\Omega(u) = 0$. -/
def IsPrefixTransparentSeq (k : ℕ) [NeZero k] {Z : Type*} (u : ℕ → Z) : Prop :=
  IsTransparentSeq (k := k) (Y := Fin k) infPrefixDist u
@[simp, grind =] theorem isPrefixTransparentSeq_iff (k : ℕ) [NeZero k] {Z : Type*} (u : ℕ → Z) :
    IsPrefixTransparentSeq k u ↔ seqPrefixOpacity k u = 0 := by
  exact isTransparentSeq_iff infPrefixDist u
/-- A sequence `u : ℕ → Z` is prefix-opaque in base `k` if $\Omega(u) = M_k$. -/
def IsPrefixOpaqueSeq (k : ℕ) [NeZero k] {Z : Type*} (u : ℕ → Z) : Prop :=
  IsOpaqueSeq (k := k) (Y := Fin k) infPrefixDist u
@[simp, grind =] theorem isPrefixOpaqueSeq_iff (k : ℕ) [NeZero k] {Z : Type*} (u : ℕ → Z) :
    IsPrefixOpaqueSeq k u ↔ seqPrefixOpacity k u = maxOpacity k (infPrefixDist (A := Fin k)) := by
  exact isOpaqueSeq_iff infPrefixDist u

/-- Uniform boundedness of constant-output distances under `infPrefixDist` when `k` is nonzero. -/
theorem infPrefixDist_bdd_const [NeZero k] :
    ∃ C : ℝ, ∀ σ : ℕ → Fin k, ∃ y : Fin k, infPrefixDist (fun _ ↦ y) σ ≤ C :=
  ⟨1, fun σ ↦ ⟨0, infPrefixDist_le_one _ σ⟩⟩
/-- Nonnegativity of `prefixOpacity` when `k` is nonzero. -/
theorem prefixOpacity_nonneg [NeZero k] (M : TauCeti.DFAO (Fin k) S Δ) : 0 ≤ prefixOpacity M := by
  exact opacity_nonneg infPrefixDist_nonneg infPrefixDist_bdd_const M
private theorem bddBelow_inf (M : TauCeti.DFAO (Fin k) S Δ) (σ : ℕ → Fin k) :
    BddBelow (Set.range fun o : S → Fin k ↦ infPrefixDist (o ∘ runInf M σ) σ) :=
  ⟨0, by rintro _ ⟨o, rfl⟩; exact infPrefixDist_nonneg _ _⟩
private theorem iInf_oneStateAutomaton_le_half (σ : ℕ → Fin k) :
    (⨅ o : Unit → Fin k, infPrefixDist (o ∘ runInf (oneStateAutomaton k) σ) σ) ≤ 1 / 2 := by
  refine (ciInf_le (bddBelow_inf (oneStateAutomaton k) σ) (fun _ ↦ σ 0)).trans ?_
  simpa using (infPrefixDist_le_inv_two_pow_iff (n := 1)).mpr fun m hm ↦ by
    obtain rfl : m = 0 := by omega
    rfl

/-- On $\mathscr{I}_k$, every $\sigma$ with $\sigma(0) \neq \sigma(1)$ attains
$\inf_{o \in \Sigma_k^S} \mathbf{d}(o(\mathscr{I}_k \sigma), \sigma) = 1 / 2$. -/
theorem iInf_oneStateAutomaton_eq_half_of_ne [NeZero k] {σ : ℕ → Fin k} (h01 : σ 0 ≠ σ 1) :
    (⨅ o : Unit → Fin k, infPrefixDist (o ∘ runInf (oneStateAutomaton k) σ) σ) = 1 / 2 := by
  refine le_antisymm (iInf_oneStateAutomaton_le_half σ) (le_ciInf fun o ↦ ?_)
  by_cases ho0 : o () = σ 0
  · simpa using inv_two_pow_le_infPrefixDist_of_ne (h := 1) (by simpa [ho0] using h01)
  · have h1 : (1 : ℝ) ≤ infPrefixDist (o ∘ runInf (oneStateAutomaton k) σ) σ := by
      simpa using inv_two_pow_le_infPrefixDist_of_ne (h := 0) (by simpa using ho0)
    linarith

/-- For $k \ge 2$, the prefix opacity of $\mathscr{I}_k$ is $1 / 2$. -/
theorem prefixOpacity_oneStateAutomaton [NeZero k] (hk : 2 ≤ k) :
    prefixOpacity (oneStateAutomaton k) = 1 / 2 := by
  rw [prefixOpacity_def, opacity_def]
  refine le_antisymm (ciSup_le iInf_oneStateAutomaton_le_half) ?_
  let σ₀ : ℕ → Fin k := fun n ↦ if n = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  have h01 : σ₀ 0 ≠ σ₀ 1 := fun h ↦ by simpa [σ₀] using congrArg Fin.val h
  have hbdd : BddAbove (Set.range fun σ : ℕ → Fin k ↦
      ⨅ o : Unit → Fin k, infPrefixDist (o ∘ runInf (oneStateAutomaton k) σ) σ) :=
    ⟨1 / 2, by rintro _ ⟨σ, rfl⟩; exact iInf_oneStateAutomaton_le_half σ⟩
  exact (iInf_oneStateAutomaton_eq_half_of_ne h01).symm.trans_le (le_ciSup hbdd σ₀)

/-- For $k \ge 2$, the maximum prefix opacity over finite accessible $k$-automata is $1 / 2$. -/
theorem maxOpacity_infPrefixDist [NeZero k] (hk : 2 ≤ k) :
    maxOpacity k (infPrefixDist (A := Fin k)) = 1 / 2 := by
  rw [maxOpacity_eq_oneState infPrefixDist_nonneg infPrefixDist_bdd_const,
    ← prefixOpacity_def, prefixOpacity_oneStateAutomaton hk]
/-- For $k \ge 2$, a $k$-automaton `M` is prefix-opaque if and only if $\Omega(M) = 1 / 2$. -/
theorem isPrefixOpaqueAutomaton_iff_eq_half {k : ℕ} [NeZero k] (hk : 2 ≤ k) {S Δ : Type*}
    (M : TauCeti.DFAO (Fin k) S Δ) : IsPrefixOpaqueAutomaton M ↔ prefixOpacity M = 1 / 2 := by
  rw [isPrefixOpaqueAutomaton_iff, maxOpacity_infPrefixDist hk]
/-- For $k \ge 2$, the prefix opacity complexity satisfies $\varpi(u) = 2 \, \Omega(u)$. -/
theorem seqPrefixOpacityComplexity_eq_two_mul {k : ℕ} [NeZero k] (hk : 2 ≤ k) {Z : Type*}
    (u : ℕ → Z) : seqPrefixOpacityComplexity k u = 2 * seqPrefixOpacity k u := by
  rw [seqPrefixOpacityComplexity_def, opacityComplexity_def, ← seqPrefixOpacity_def,
    maxOpacity_infPrefixDist hk]; ring
/-- For $k \ge 2$, `u` is prefix-transparent if and only if $\varpi(u) = 0$. -/
theorem isPrefixTransparentSeq_iff_complexity_eq_zero {k : ℕ} [NeZero k] (hk : 2 ≤ k) {Z : Type*}
    (u : ℕ → Z) : IsPrefixTransparentSeq k u ↔ seqPrefixOpacityComplexity k u = 0 := by
  exact isTransparentSeq_iff_opacityComplexity_eq_zero
    (by rw [maxOpacity_infPrefixDist hk]; norm_num) u
/-- For $k \ge 2$, `u` is prefix-opaque if and only if $\varpi(u) = 1$. -/
theorem isPrefixOpaqueSeq_iff_complexity_eq_one {k : ℕ} [NeZero k] (hk : 2 ≤ k) {Z : Type*}
    (u : ℕ → Z) : IsPrefixOpaqueSeq k u ↔ seqPrefixOpacityComplexity k u = 1 := by
  exact isOpaqueSeq_iff_opacityComplexity_eq_one (by rw [maxOpacity_infPrefixDist hk]; norm_num) u

/-! ### Finite-word supremum formula -/

private theorem exists_eq_ciInf {α : Type*} [Finite α] [Nonempty α] (f : α → ℝ) :
    ∃ a : α, f a = ⨅ x : α, f x := by
  cases nonempty_fintype α
  obtain ⟨a, _, ha⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  exact ⟨a, le_antisymm (le_ciInf fun x ↦ ha x (Finset.mem_univ x))
    (ciInf_le ⟨f a, by rintro _ ⟨x, rfl⟩; exact ha x (Finset.mem_univ x)⟩ a)⟩
private theorem getElem?_map_runFin_of_lt {Y : Type*} (M : TauCeti.DFAO (Fin k) S Δ) (o : S → Y)
    {η : List (Fin k)} {m : ℕ} (hm : m < η.length) :
    ((runFin M η).map o)[m]? = some (o (M.eval (η.take (m + 1)))) := by
  rw [List.getElem?_map, getElem?_runFin]; split_ifs; rfl
private theorem get?_fin_map_runFin_eq_iff (M : TauCeti.DFAO (Fin k) S Δ) (o : S → Fin k)
    {η : List (Fin k)} {m : ℕ} (hm : m < η.length) :
    (Word.fin ((runFin M η).map o)).get? m = (Word.fin η).get? m ↔
      o (M.eval (η.take (m + 1))) = η[m] := by
  rw [Word.get?_fin, Word.get?_fin, getElem?_map_runFin_of_lt M o hm,
    List.getElem?_eq_getElem hm, Option.some.injEq]

/-- Prefix distance $\mathbf{d}(o(\mathscr{A}\eta), \eta)$ along the finite run of `M` on `η`. -/
noncomputable def finRunOutputDist (M : TauCeti.DFAO (Fin k) S Δ) (o : S → Fin k)
    (η : List (Fin k)) : ℝ := Word.prefixDist (Word.fin ((runFin M η).map o)) (Word.fin η)
theorem finRunOutputDist_def (M : TauCeti.DFAO (Fin k) S Δ) (o : S → Fin k) (η : List (Fin k)) :
    finRunOutputDist M o η =
      Word.prefixDist (Word.fin ((runFin M η).map o)) (Word.fin η) := by rfl
private theorem bddBelow_fin_inner (M : TauCeti.DFAO (Fin k) S Δ) (η : List (Fin k)) :
    BddBelow (Set.range fun o : S → Fin k ↦ finRunOutputDist M o η) :=
  ⟨0, by rintro _ ⟨o, rfl⟩; exact Word.prefixDist_nonneg _ _⟩
private theorem bddAbove_fin_outer [NeZero k] (M : TauCeti.DFAO (Fin k) S Δ) :
    BddAbove (Set.range fun η : List (Fin k) ↦ ⨅ o : S → Fin k, finRunOutputDist M o η) :=
  ⟨1, by rintro _ ⟨η, rfl⟩; exact ((ciInf_le (bddBelow_fin_inner M η) (fun _ ↦ 0)).trans
    (Word.prefixDist_le_one _ _))⟩

/-- Finite-word supremum formula: $\Omega(\mathscr{A}) = \sup_{\eta \in \Sigma_k^*}
\inf_{o \in \Sigma_k^S} \mathbf{d}(o(\mathscr{A}\eta), \eta)$. -/
theorem prefixOpacity_eq_iSup_fin [NeZero k] [Finite S] (M : TauCeti.DFAO (Fin k) S Δ) :
    prefixOpacity M =
      ⨆ η : List (Fin k), ⨅ o : S → Fin k,
        Word.prefixDist (Word.fin ((runFin M η).map o)) (Word.fin η) := by
  let R : ℝ := ⨆ η : List (Fin k), ⨅ o : S → Fin k, finRunOutputDist M o η
  change prefixOpacity M = R
  have hR0 : 0 ≤ R := (le_ciInf fun _ ↦ Word.prefixDist_nonneg _ _).trans
    (le_ciSup (bddAbove_fin_outer M) [])
  refine le_antisymm ?_ ?_
  · rw [prefixOpacity_def, opacity_def]; refine ciSup_le fun σ ↦ ?_
    by_contra hlt
    have hgt : R < ⨅ o : S → Fin k, infPrefixDist (o ∘ runInf M σ) σ := lt_of_not_ge hlt
    obtain ⟨N, hN⟩ :=
      exists_pow_lt_of_lt_one (lt_of_le_of_lt hR0 hgt) (by norm_num : (1 / 2 : ℝ) < 1)
    let η : List (Fin k) := (List.range N).map σ
    obtain ⟨o, ho⟩ := exists_eq_ciInf fun o : S → Fin k ↦ finRunOutputDist M o η
    have hcell : ∀ m < N, (Word.fin ((runFin M η).map o)).get? m = (Word.fin η).get? m →
        (o ∘ runInf M σ) m = σ m := fun m hm heq ↦ by
      have hrun := (runInf_eq_eval_take M σ (η := η) (m := m) fun j hj ↦ by
        simp [η, lt_of_le_of_lt hj hm]).2
      simpa [Function.comp, hrun, η, hm] using
        (get?_fin_map_runFin_eq_iff M o (by simpa [η] using hm)).mp heq
    have hle2 : infPrefixDist (o ∘ runInf M σ) σ ≤
        max (finRunOutputDist M o η) ((1 / 2 : ℝ) ^ N) := by
      by_cases hfin : Word.fin ((runFin M η).map o) = Word.fin η
      · exact le_max_of_le_right (infPrefixDist_le_inv_two_pow_iff.mpr fun m hm ↦
          hcell m hm (by rw [hfin]))
      · rw [finRunOutputDist_def, Word.prefixDist_of_ne hfin]
        have hle := (infPrefixDist_le_inv_two_pow_iff (n := min (Word.firstDiff hfin) N)).mpr
          fun m hm ↦ hcell m (lt_of_lt_of_le hm (min_le_right _ _))
            (Word.get?_eq_of_lt_firstDiff hfin (lt_of_lt_of_le hm (min_le_left _ _)))
        rcases le_total (Word.firstDiff hfin) N with h | h
        · rw [min_eq_left h] at hle; exact le_max_of_le_left hle
        · rw [min_eq_right h] at hle; exact le_max_of_le_right hle
    exact not_lt_of_ge ((ciInf_le (bddBelow_inf M σ) o).trans hle2)
      (max_lt (lt_of_le_of_lt (ho ▸ le_ciSup (bddAbove_fin_outer M) η) hgt) hN)
  · refine ciSup_le fun η ↦ ?_
    let σ : ℕ → Fin k := fun n ↦ if h : n < η.length then η[n] else 0
    have hpad : ∀ o : S → Fin k, finRunOutputDist M o η ≤ infPrefixDist (o ∘ runInf M σ) σ :=
      fun o ↦ by
      have hcell : ∀ m : ℕ, o (runInf M σ m) = σ m →
          (Word.fin ((runFin M η).map o)).get? m = (Word.fin η).get? m := fun m hm ↦ by
        by_cases hlt : m < η.length
        · have hrun := (runInf_eq_eval_take M σ (η := η) (m := m) fun j hj ↦ by
            simp [σ, lt_of_le_of_lt hj hlt]).2
          exact (get?_fin_map_runFin_eq_iff M o hlt).mpr (by simpa [σ, hlt, ← hrun] using hm)
        · have hge := Nat.le_of_not_lt hlt
          rw [Word.get?_fin, Word.get?_fin, List.getElem?_eq_none (by simpa using hge),
            List.getElem?_eq_none hge]
      by_cases hinf : Word.inf (o ∘ runInf M σ) = Word.inf σ
      · rw [finRunOutputDist_def, Word.ext_get? fun m ↦ hcell m (congrFun (Word.inf.inj hinf) m),
          Word.prefixDist_self]
        exact infPrefixDist_nonneg _ _
      · rw [finRunOutputDist_def, infPrefixDist_apply, Word.prefixDist_of_ne hinf,
          Word.prefixDist_le_inv_two_pow_iff]
        exact fun m hm ↦ hcell m (by simpa using Word.get?_eq_of_lt_firstDiff hinf hm)
    have hbdd_out : BddAbove (Set.range fun τ : ℕ → Fin k ↦
        ⨅ o : S → Fin k, infPrefixDist (o ∘ runInf M τ) τ) :=
      ⟨1, by rintro _ ⟨τ, rfl⟩; exact ((ciInf_le (bddBelow_inf M τ) (fun _ ↦ 0)).trans
        (infPrefixDist_le_one _ _))⟩
    rw [prefixOpacity_def, opacity_def]
    exact (le_ciInf fun o ↦ (ciInf_le (bddBelow_fin_inner M η) o).trans (hpad o)).trans
      (le_ciSup hbdd_out σ)

/-! ### Homogeneous and inhomogeneous paths and exact computation of prefix opacity -/

/-- A directed path `p` is homogeneous if for each state `s`, all edges in `p` ending at `s` have
the same label. -/
def IsHomogeneousPath (p : List (S × Fin k × S)) : Prop :=
  ∀ s : S, ∀ r₁ r₂ : S, ∀ a₁ a₂ : Fin k, (r₁, a₁, s) ∈ p → (r₂, a₂, s) ∈ p → a₁ = a₂
theorem isHomogeneousPath_def (p : List (S × Fin k × S)) :
    IsHomogeneousPath p =
      ∀ s : S, ∀ r₁ r₂ : S, ∀ a₁ a₂ : Fin k, (r₁, a₁, s) ∈ p → (r₂, a₂, s) ∈ p → a₁ = a₂ := by rfl

/-- A directed path `p` is inhomogeneous if it is not homogeneous. -/
def IsInhomogeneousPath (p : List (S × Fin k × S)) : Prop := ¬ IsHomogeneousPath p
theorem isInhomogeneousPath_def (p : List (S × Fin k × S)) :
    IsInhomogeneousPath p = ¬ IsHomogeneousPath p := by rfl
@[simp, grind =] theorem isInhomogeneousPath_iff (p : List (S × Fin k × S)) :
    IsInhomogeneousPath p ↔ ¬ IsHomogeneousPath p := by rfl

/-- Index characterization of `IsHomogeneousPath` on `pathFin M η`. -/
theorem isHomogeneousPath_pathFin_iff (M : TauCeti.DFAO (Fin k) S Δ) (η : List (Fin k)) :
    IsHomogeneousPath (pathFin M η) ↔
      ∀ (i j : ℕ) (hi : i < η.length) (hj : j < η.length),
        M.eval (η.take (i + 1)) = M.eval (η.take (j + 1)) → η[i] = η[j] := by
  rw [isHomogeneousPath_def, pathFin_def]
  refine ⟨fun h i j hi hj heval ↦
    h (M.eval (η.take (i + 1))) (M.eval (η.take i)) (M.eval (η.take j)) η[i] η[j]
      (List.mem_ofFn.mpr ⟨⟨i, hi⟩, rfl⟩) (List.mem_ofFn.mpr ⟨⟨j, hj⟩, by simp [heval]⟩),
    fun h s r₁ r₂ a₁ a₂ h₁ h₂ ↦ ?_⟩
  obtain ⟨⟨i, hi⟩, heq₁⟩ := List.mem_ofFn.mp h₁; obtain ⟨⟨j, hj⟩, heq₂⟩ := List.mem_ofFn.mp h₂
  rcases Prod.mk.inj heq₁ with ⟨_, heq₁'⟩; rcases Prod.mk.inj heq₁' with ⟨rfl, rfl⟩
  rcases Prod.mk.inj heq₂ with ⟨_, heq₂'⟩; rcases Prod.mk.inj heq₂' with ⟨rfl, hs₂⟩
  exact h i j hi hj hs₂.symm

/-- Every path of length at most `1` is homogeneous. -/
theorem isHomogeneousPath_pathFin_of_length_le_one (M : TauCeti.DFAO (Fin k) S Δ)
    {η : List (Fin k)} (h : η.length ≤ 1) : IsHomogeneousPath (pathFin M η) := by
  rw [isHomogeneousPath_pathFin_iff]; intro i j hi hj _; obtain rfl : i = j := by omega
  rfl
private theorem take_take_succ {α : Type*} (l : List α) {i n : ℕ} (hi : i < n) :
    (l.take n).take (i + 1) = l.take (i + 1) := by rw [List.take_take, min_eq_left (by omega)]
private theorem isHomogeneousPath_take (M : TauCeti.DFAO (Fin k) S Δ) {η : List (Fin k)} (n : ℕ)
    (hhom : IsHomogeneousPath (pathFin M η)) : IsHomogeneousPath (pathFin M (η.take n)) := by
  rw [isHomogeneousPath_pathFin_iff] at hhom ⊢; intro i j hi hj heval
  rw [take_take_succ η (lt_of_lt_of_le hi (List.length_take_le n η)),
    take_take_succ η (lt_of_lt_of_le hj (List.length_take_le n η))] at heval
  simpa [List.getElem_take] using hhom i j (lt_of_lt_of_le hi (List.length_take_le' n η))
    (lt_of_lt_of_le hj (List.length_take_le' n η)) heval
private theorem exists_output_map_eq_iff_isHomogeneousPath [NeZero k]
    (M : TauCeti.DFAO (Fin k) S Δ) (η : List (Fin k)) :
    (∃ o : S → Fin k, (runFin M η).map o = η) ↔ IsHomogeneousPath (pathFin M η) := by
  rw [isHomogeneousPath_pathFin_iff]; constructor
  · rintro ⟨o, ho⟩ i j hi hj heval
    have hi' := (get?_fin_map_runFin_eq_iff M o hi).mp (by simp [ho])
    exact hi'.symm.trans ((congrArg o heval).trans
      ((get?_fin_map_runFin_eq_iff M o hj).mp (by simp [ho])))
  · intro hhom; classical
    let o : S → Fin k := fun s ↦
      if h : ∃ i : Fin η.length, M.eval (η.take (i.1 + 1)) = s then
        η[(Classical.choose h).1] else 0
    refine ⟨o, List.ext_getElem? fun i ↦ ?_⟩
    by_cases hi : i < η.length
    · rw [getElem?_map_runFin_of_lt M o hi, List.getElem?_eq_getElem hi]
      have hex : ∃ j : Fin η.length, M.eval (η.take (j.1 + 1)) = M.eval (η.take (i + 1)) :=
        ⟨⟨i, hi⟩, rfl⟩
      simp only [o, hex, ↓reduceDIte]
      exact congrArg some
        (hhom (Classical.choose hex).1 i (Classical.choose hex).2 hi (Classical.choose_spec hex))
    · have hge := Nat.le_of_not_lt hi
      rw [List.getElem?_eq_none (by simpa using hge), List.getElem?_eq_none hge]
private theorem longestHomPrefix_aux (M : TauCeti.DFAO (Fin k) S Δ) (η : List (Fin k)) :
    ∃ m : ℕ, m = η.length ∨ IsInhomogeneousPath (pathFin M (η.take (m + 1))) :=
  ⟨η.length, Or.inl rfl⟩

/-- Length of the longest homogeneous prefix of `pathFin M η` (`η.length` when homogeneous). -/
noncomputable def longestHomPrefix (M : TauCeti.DFAO (Fin k) S Δ) (η : List (Fin k)) : ℕ := by
  classical exact Nat.find (longestHomPrefix_aux M η)
/-- For an inhomogeneous path `pathFin M η`, `longestHomPrefix M η < η.length`. -/
theorem longestHomPrefix_lt_length {M : TauCeti.DFAO (Fin k) S Δ} {η : List (Fin k)}
    (hinhom : IsInhomogeneousPath (pathFin M η)) : longestHomPrefix M η < η.length := by
  classical
  have hgt : 1 < η.length := Nat.lt_of_not_ge fun hle ↦
    hinhom (isHomogeneousPath_pathFin_of_length_le_one M hle)
  have hsub : η.length - 1 + 1 = η.length := by omega
  have hmin : longestHomPrefix M η ≤ η.length - 1 := Nat.find_min' (longestHomPrefix_aux M η)
    (m := η.length - 1) (Or.inr (by simpa [hsub] using hinhom))
  omega
/-- For inhomogeneous `pathFin M η`, `pathFin M (η.take (longestHomPrefix M η + 1))` is
inhomogeneous. -/
theorem isInhomogeneousPath_take_succ_longestHomPrefix {M : TauCeti.DFAO (Fin k) S Δ}
    {η : List (Fin k)} (hinhom : IsInhomogeneousPath (pathFin M η)) :
    IsInhomogeneousPath (pathFin M (η.take (longestHomPrefix M η + 1))) := by
  classical
  exact (Nat.find_spec (longestHomPrefix_aux M η)).resolve_left
    (ne_of_lt (longestHomPrefix_lt_length hinhom))
/-- For an inhomogeneous path `pathFin M η`, `1 ≤ longestHomPrefix M η`. -/
theorem one_le_longestHomPrefix {M : TauCeti.DFAO (Fin k) S Δ} {η : List (Fin k)}
    (hinhom : IsInhomogeneousPath (pathFin M η)) : 1 ≤ longestHomPrefix M η := by
  by_contra hlt; have hzero : longestHomPrefix M η = 0 := by omega
  have hspec := isInhomogeneousPath_take_succ_longestHomPrefix hinhom; rw [hzero] at hspec
  exact hspec (isHomogeneousPath_pathFin_of_length_le_one M (List.length_take_le 1 η))
/-- The prefix of length `longestHomPrefix M η` of `pathFin M η` is always homogeneous. -/
theorem isHomogeneousPath_take_longestHomPrefix (M : TauCeti.DFAO (Fin k) S Δ)
    (η : List (Fin k)) : IsHomogeneousPath (pathFin M (η.take (longestHomPrefix M η))) := by
  classical
  by_cases hinhom : IsInhomogeneousPath (pathFin M η)
  · have h1 := one_le_longestHomPrefix hinhom
    have hlt : longestHomPrefix M η - 1 < longestHomPrefix M η := by omega
    have hnot := Nat.find_min (longestHomPrefix_aux M η) (m := longestHomPrefix M η - 1) hlt
    have hsub : longestHomPrefix M η - 1 + 1 = longestHomPrefix M η := by omega
    by_contra hbad; exact hnot (Or.inr (by rwa [hsub]))
  · exact isHomogeneousPath_take M _ (not_not.mp hinhom)

/-- If `pathFin M η` is inhomogeneous and `h = longestHomPrefix M η`, then
$\inf_{o \in \Sigma_k^S} \mathbf{d}(o(\mathscr{A}\eta), \eta) = (1 / 2)^h$. -/
theorem iInf_prefixDist_eq_inv_two_pow_longestHomPrefix [NeZero k] (M : TauCeti.DFAO (Fin k) S Δ)
    {η : List (Fin k)} (hinhom : IsInhomogeneousPath (pathFin M η)) :
    (⨅ o : S → Fin k, Word.prefixDist (Word.fin ((runFin M η).map o)) (Word.fin η)) =
      (1 / 2 : ℝ) ^ longestHomPrefix M η := by
  let h := longestHomPrefix M η
  have hh_lt : h < η.length := longestHomPrefix_lt_length hinhom
  have hhom : IsHomogeneousPath (pathFin M (η.take h)) :=
    isHomogeneousPath_take_longestHomPrefix M η
  have hex_conflict : ∃ (j : ℕ) (hj : j < h),
      M.eval (η.take (j + 1)) = M.eval (η.take (h + 1)) ∧ η[j]'(lt_trans hj hh_lt) ≠ η[h] := by
    by_contra hall; push Not at hall
    apply isInhomogeneousPath_take_succ_longestHomPrefix hinhom
    rw [isHomogeneousPath_pathFin_iff]; intro i j hi hj heval
    rw [List.length_take_of_le (Nat.succ_le_of_lt hh_lt)] at hi hj
    rw [take_take_succ η hi, take_take_succ η hj] at heval; simp only [List.getElem_take]
    by_cases hih : i < h
    · by_cases hjh : j < h
      · have hlen_h : (η.take h).length = h := List.length_take_of_le (le_of_lt hh_lt)
        have heq_ij := (isHomogeneousPath_pathFin_iff M (η.take h)).mp hhom i j
          (by simpa [hlen_h] using hih) (by simpa [hlen_h] using hjh)
          (by rwa [take_take_succ η hih, take_take_succ η hjh])
        simpa [List.getElem_take] using heq_ij
      · obtain rfl : j = h := by omega
        exact hall i hih heval
    · obtain rfl : i = h := by omega
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjh | rfl
      · exact (hall j hjh heval.symm).symm
      · rfl
  obtain ⟨j, hj_lt, heval_jh, hne_jh⟩ := hex_conflict
  have hj_η : j < η.length := lt_trans hj_lt hh_lt
  have hlower : ∀ o : S → Fin k, (1 / 2 : ℝ) ^ h ≤ finRunOutputDist M o η := fun o ↦ by
    by_cases hoj : o (M.eval (η.take (j + 1))) = η[j]
    · exact Word.inv_two_pow_le_prefixDist_of_get?_ne
        ((get?_fin_map_runFin_eq_iff M o hh_lt).not.mpr (heval_jh ▸ hoj ▸ hne_jh))
    · refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_of_lt hj_lt)).trans ?_
      exact Word.inv_two_pow_le_prefixDist_of_get?_ne
        ((get?_fin_map_runFin_eq_iff M o hj_η).not.mpr hoj)
  refine le_antisymm ?_ (le_ciInf hlower)
  obtain ⟨o₀, ho₀⟩ := (exists_output_map_eq_iff_isHomogeneousPath M (η.take h)).mpr hhom
  refine (ciInf_le (bddBelow_fin_inner M η) o₀).trans (Word.prefixDist_le_inv_two_pow_iff.mpr ?_)
  intro m hm
  have hm_th : m < (η.take h).length := by rw [List.length_take_of_le (le_of_lt hh_lt)]; exact hm
  have hth := (get?_fin_map_runFin_eq_iff M o₀ hm_th).mp (by simp [ho₀])
  rw [take_take_succ η hm, List.getElem_take] at hth
  exact (get?_fin_map_runFin_eq_iff M o₀ (lt_trans hm hh_lt)).mpr hth

/-- A finite $k$-automaton `M` is prefix-transparent iff all `pathFin M η` are homogeneous. -/
theorem isPrefixTransparentAutomaton_iff_forall_isHomogeneousPath [NeZero k] [Finite S]
    (M : TauCeti.DFAO (Fin k) S Δ) :
    IsPrefixTransparentAutomaton M ↔ ∀ η : List (Fin k), IsHomogeneousPath (pathFin M η) := by
  rw [isPrefixTransparentAutomaton_iff, prefixOpacity_eq_iSup_fin]; constructor
  · intro h0 η
    have hle := (le_ciSup (bddAbove_fin_outer M) η).trans h0.le
    obtain ⟨o, ho⟩ := exists_eq_ciInf fun o : S → Fin k ↦ finRunOutputDist M o η
    have hdist0 := le_antisymm (ho.trans_le hle) (Word.prefixDist_nonneg _ _)
    exact (exists_output_map_eq_iff_isHomogeneousPath M η).mp
      ⟨o, Word.fin.inj (Word.eq_of_prefixDist_eq_zero hdist0)⟩
  · intro hall
    refine le_antisymm (ciSup_le fun η ↦ ?_) ((le_ciInf fun _ ↦ Word.prefixDist_nonneg _ _).trans
      (le_ciSup (bddAbove_fin_outer M) []))
    obtain ⟨o, ho⟩ := (exists_output_map_eq_iff_isHomogeneousPath M η).mpr (hall η)
    exact (ciInf_le (bddBelow_fin_inner M η) o).trans (by simp [finRunOutputDist_def, ho])

private theorem exists_length_inhomogeneousPath [NeZero k] [Finite S]
    (M : TauCeti.DFAO (Fin k) S Δ) (hnot : ¬ IsPrefixTransparentAutomaton M) :
    ∃ l : ℕ, ∃ η : List (Fin k), η.length = l ∧ IsInhomogeneousPath (pathFin M η) := by
  rw [isPrefixTransparentAutomaton_iff_forall_isHomogeneousPath] at hnot
  push Not at hnot; obtain ⟨η, hη⟩ := hnot; exact ⟨η.length, η, rfl, hη⟩
/-- Minimum length $\ell \ge 2$ of an inhomogeneous path on a non-transparent finite `M`. -/
noncomputable def shortestInhomogeneousLength [NeZero k] [Finite S] (M : TauCeti.DFAO (Fin k) S Δ)
    (hnot : ¬ IsPrefixTransparentAutomaton M) : ℕ := by
  classical exact Nat.find (exists_length_inhomogeneousPath M hnot)
/-- Existence of an inhomogeneous path on `M` of length `shortestInhomogeneousLength M hnot`. -/
theorem exists_inhomogeneousPath_of_shortestInhomogeneousLength [NeZero k] [Finite S]
    (M : TauCeti.DFAO (Fin k) S Δ) (hnot : ¬ IsPrefixTransparentAutomaton M) :
    ∃ η : List (Fin k), η.length = shortestInhomogeneousLength M hnot ∧
      IsInhomogeneousPath (pathFin M η) := by
  classical exact Nat.find_spec (exists_length_inhomogeneousPath M hnot)
/-- Every path strictly shorter than `shortestInhomogeneousLength M hnot` is homogeneous. -/
theorem isHomogeneousPath_of_length_lt_shortestInhomogeneousLength [NeZero k] [Finite S]
    (M : TauCeti.DFAO (Fin k) S Δ) (hnot : ¬ IsPrefixTransparentAutomaton M) {η : List (Fin k)}
    (hlen : η.length < shortestInhomogeneousLength M hnot) : IsHomogeneousPath (pathFin M η) := by
  classical
  by_contra hinhom
  exact Nat.find_min (exists_length_inhomogeneousPath M hnot) hlen ⟨η, rfl, hinhom⟩
/-- Every inhomogeneous path on a non-transparent finite $k$-automaton has length $\ge 2$. -/
theorem two_le_shortestInhomogeneousLength [NeZero k] [Finite S] (M : TauCeti.DFAO (Fin k) S Δ)
    (hnot : ¬ IsPrefixTransparentAutomaton M) : 2 ≤ shortestInhomogeneousLength M hnot := by
  obtain ⟨η, hlen, hinhom⟩ := exists_inhomogeneousPath_of_shortestInhomogeneousLength M hnot
  by_contra hlt; exact hinhom (isHomogeneousPath_pathFin_of_length_le_one M (by omega))

/-- If every path shorter than `l` on `M` is homogeneous and `η₀` has length `l` with an
inhomogeneous path, then $\Omega(M) = 1 / 2^{l - 1}$. -/
theorem prefixOpacity_eq_of_shortest_witness [NeZero k] [Finite S] (M : TauCeti.DFAO (Fin k) S Δ)
    {l : ℕ} (hmin : ∀ η : List (Fin k), η.length < l → IsHomogeneousPath (pathFin M η))
    {η₀ : List (Fin k)} (hlen : η₀.length = l) (hinhom : IsInhomogeneousPath (pathFin M η₀)) :
    prefixOpacity M = 1 / (2 : ℝ) ^ (l - 1) := by
  rw [prefixOpacity_eq_iSup_fin, ← one_div_pow]
  refine le_antisymm (ciSup_le fun η ↦ ?_) ?_
  · by_cases hη : IsHomogeneousPath (pathFin M η)
    · obtain ⟨o, ho⟩ := (exists_output_map_eq_iff_isHomogeneousPath M η).mpr hη
      have h0 : finRunOutputDist M o η = 0 := by simp [finRunOutputDist_def, ho]
      exact ((ciInf_le (bddBelow_fin_inner M η) o).trans_eq h0).trans (by positivity)
    · have hinhom_η : IsInhomogeneousPath (pathFin M η) := hη
      rw [iInf_prefixDist_eq_inv_two_pow_longestHomPrefix M hinhom_η]
      have hge_l : l ≤ (η.take (longestHomPrefix M η + 1)).length := Nat.le_of_not_lt fun hlt ↦
        isInhomogeneousPath_take_succ_longestHomPrefix hinhom_η (hmin _ hlt)
      have hle_succ := hge_l.trans (List.length_take_le _ η)
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  · have hlt_l : longestHomPrefix M η₀ < l := hlen ▸ longestHomPrefix_lt_length hinhom
    have hle_pow : (1 / 2 : ℝ) ^ (l - 1) ≤ (1 / 2 : ℝ) ^ longestHomPrefix M η₀ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [← iInf_prefixDist_eq_inv_two_pow_longestHomPrefix M hinhom] at hle_pow
    exact hle_pow.trans (le_ciSup (bddAbove_fin_outer M) η₀)

/-- For a non-transparent finite $k$-automaton `M`, $\Omega(M) = 1 / 2^{\ell - 1}$ where
$\ell \ge 2$ is the shortest inhomogeneous path length. -/
theorem prefixOpacity_eq_inv_two_pow_shortestInhomogeneousLength [NeZero k] [Finite S]
    (M : TauCeti.DFAO (Fin k) S Δ) (hnot : ¬ IsPrefixTransparentAutomaton M) :
    prefixOpacity M = 1 / (2 : ℝ) ^ (shortestInhomogeneousLength M hnot - 1) := by
  obtain ⟨η₀, hlen, hinhom⟩ := exists_inhomogeneousPath_of_shortestInhomogeneousLength M hnot
  exact prefixOpacity_eq_of_shortest_witness M
    (fun _ h ↦ isHomogeneousPath_of_length_lt_shortestInhomogeneousLength M hnot h) hlen hinhom

/-! ### Homogeneous states and automata and characterizations of transparency and opaqueness -/

/-- State `s` of `M` is homogeneous of type `σ` if every transition into `s` has label `σ`. -/
def IsHomogeneousStateOfType (M : TauCeti.DFAO (Fin k) S Δ) (s : S) (σ : Fin k) : Prop :=
  ∀ r : S, ∀ τ : Fin k, M.step r τ = s → τ = σ
theorem isHomogeneousStateOfType_def (M : TauCeti.DFAO (Fin k) S Δ) (s : S) (σ : Fin k) :
    IsHomogeneousStateOfType M s σ = ∀ r : S, ∀ τ : Fin k, M.step r τ = s → τ = σ := by rfl
@[simp, grind =] theorem isHomogeneousStateOfType_iff (M : TauCeti.DFAO (Fin k) S Δ) (s : S)
    (σ : Fin k) : IsHomogeneousStateOfType M s σ ↔ ∀ r : S, ∀ τ : Fin k, M.step r τ = s → τ = σ :=
  by rfl
/-- State `s` of `M` is homogeneous if it is homogeneous of type `σ` for some `σ : Fin k`. -/
def IsHomogeneousState (M : TauCeti.DFAO (Fin k) S Δ) (s : S) : Prop :=
  ∃ σ : Fin k, IsHomogeneousStateOfType M s σ
theorem isHomogeneousState_def (M : TauCeti.DFAO (Fin k) S Δ) (s : S) :
    IsHomogeneousState M s = ∃ σ : Fin k, IsHomogeneousStateOfType M s σ := by rfl
@[simp, grind =] theorem isHomogeneousState_iff (M : TauCeti.DFAO (Fin k) S Δ) (s : S) :
    IsHomogeneousState M s ↔ ∃ σ : Fin k, ∀ r : S, ∀ τ : Fin k, M.step r τ = s → τ = σ := by
  simp [isHomogeneousState_def]
/-- State `s` of `M` is inhomogeneous if it is not homogeneous. -/
def IsInhomogeneousState (M : TauCeti.DFAO (Fin k) S Δ) (s : S) : Prop := ¬ IsHomogeneousState M s
theorem isInhomogeneousState_def (M : TauCeti.DFAO (Fin k) S Δ) (s : S) :
    IsInhomogeneousState M s = ¬ IsHomogeneousState M s := by rfl
@[simp, grind =] theorem isInhomogeneousState_iff (M : TauCeti.DFAO (Fin k) S Δ) (s : S) :
    IsInhomogeneousState M s ↔ ¬ IsHomogeneousState M s := by rfl
/-- A $k$-automaton `M` is homogeneous if all of its states are homogeneous. -/
def IsHomogeneousAutomaton (M : TauCeti.DFAO (Fin k) S Δ) : Prop :=
  ∀ s : S, IsHomogeneousState M s
theorem isHomogeneousAutomaton_def (M : TauCeti.DFAO (Fin k) S Δ) :
    IsHomogeneousAutomaton M = ∀ s : S, IsHomogeneousState M s := by rfl
@[simp, grind =] theorem isHomogeneousAutomaton_iff (M : TauCeti.DFAO (Fin k) S Δ) :
    IsHomogeneousAutomaton M ↔ ∀ s : S, IsHomogeneousState M s := by rfl

/-- Every homogeneous $k$-automaton admits `o : S → Fin k` satisfying $o(\mathscr{A}\eta) = \eta$
for all $\eta \in \Sigma_k^*$. -/
theorem exists_exact_output_of_isHomogeneousAutomaton {M : TauCeti.DFAO (Fin k) S Δ}
    (hM : IsHomogeneousAutomaton M) :
    ∃ o : S → Fin k, ∀ η : List (Fin k), (runFin M η).map o = η := by
  choose o ho using fun s ↦ (isHomogeneousState_iff M s).mp (hM s)
  refine ⟨o, fun η ↦ List.ext_getElem? fun m ↦ ?_⟩
  by_cases hm : m < η.length
  · rw [getElem?_map_runFin_of_lt M o hm, List.getElem?_eq_getElem hm,
      List.take_succ_eq_append_getElem hm, M.eval_append_singleton]
    exact congrArg some (ho (M.step (M.eval (η.take m)) η[m]) (M.eval (η.take m)) η[m] rfl).symm
  · have hge := Nat.le_of_not_lt hm
    rw [List.getElem?_eq_none (by simpa using hge), List.getElem?_eq_none hge]
/-- Every homogeneous $k$-automaton admits `o : S → Fin k` satisfying $o(\mathscr{A}\sigma) =
\sigma$ for all $\sigma \in \Sigma_k^{\mathbb{N}}$. -/
theorem exists_exact_output_inf_of_isHomogeneousAutomaton {M : TauCeti.DFAO (Fin k) S Δ}
    (hM : IsHomogeneousAutomaton M) : ∃ o : S → Fin k, ∀ σ : ℕ → Fin k, o ∘ runInf M σ = σ := by
  choose o ho using fun s ↦ (isHomogeneousState_iff M s).mp (hM s)
  exact ⟨o, fun σ ↦ funext fun m ↦ by cases m <;> simpa [Function.comp] using (ho _ _ _ rfl).symm⟩
/-- Every homogeneous $k$-automaton is prefix-transparent. -/
theorem IsHomogeneousAutomaton.isPrefixTransparentAutomaton [NeZero k]
    {M : TauCeti.DFAO (Fin k) S Δ} (hM : IsHomogeneousAutomaton M) :
    IsPrefixTransparentAutomaton M := by
  rw [isPrefixTransparentAutomaton_iff]
  obtain ⟨o, ho⟩ := exists_exact_output_inf_of_isHomogeneousAutomaton hM
  refine le_antisymm ?_ (prefixOpacity_nonneg M); rw [prefixOpacity_def, opacity_def]
  exact ciSup_le fun σ ↦ (ciInf_le (bddBelow_inf M σ) o).trans (by rw [ho σ, infPrefixDist_self])

/-- Every strictly accessible prefix-transparent finite $k$-automaton is homogeneous. -/
theorem isHomogeneousAutomaton_of_isPrefixTransparentAutomaton_of_isStrictlyAccessible [NeZero k]
    [Finite S] {M : TauCeti.DFAO (Fin k) S Δ} (htrans : IsPrefixTransparentAutomaton M)
    (hstrict : IsStrictlyAccessible M) : IsHomogeneousAutomaton M := by
  intro s
  suffices hall : ∀ (s₁ s₂ : S) (σ₁ σ₂ : Fin k), M.step s₁ σ₁ = s → M.step s₂ σ₂ = s → σ₁ = σ₂ by
    rw [isHomogeneousState_iff]
    by_cases hex : ∃ (s₁ : S) (σ₁ : Fin k), M.step s₁ σ₁ = s
    · obtain ⟨s₁, σ₁, h₁⟩ := hex; exact ⟨σ₁, fun r τ hr ↦ hall r s₁ τ σ₁ hr h₁⟩
    · push Not at hex; exact ⟨0, fun r τ hr ↦ False.elim (hex r τ hr)⟩
  intro s₁ s₂ σ₁ σ₂ h₁ h₂
  obtain ⟨w₁, hw₁⟩ := (isStrictlyAccessible_iff M).mp hstrict M.start s₁
  obtain ⟨w₂, hw₂⟩ := (isStrictlyAccessible_iff M).mp hstrict s s₂
  let u : List (Fin k) := w₁ ++ [σ₁]; let v : List (Fin k) := u ++ w₂
  let η : List (Fin k) := v ++ [σ₂]
  have hhom := (isHomogeneousPath_pathFin_iff M η).mp
    ((isPrefixTransparentAutomaton_iff_forall_isHomogeneousPath M).mp htrans η)
  have hi_lt : w₁.length < η.length := by simp [η, v, u]
  have hj_lt : v.length < η.length := by simp [η]
  have htake_i : η.take (w₁.length + 1) = u := by
    have hassoc : η = u ++ (w₂ ++ [σ₂]) := by simp [η, v, List.append_assoc]
    rw [hassoc, List.take_left' (by simp [u])]
  have heval_u : M.eval u = s := by
    rw [M.eval_append_singleton, TauCeti.DFAO.eval_eq_evalFrom, hw₁, h₁]
  have heval_η : M.eval η = s := by
    rw [M.eval_append_singleton, TauCeti.DFAO.eval_eq_evalFrom, M.evalFrom_append,
      ← TauCeti.DFAO.eval_eq_evalFrom, heval_u, hw₂, h₂]
  have h_eq := hhom w₁.length v.length hi_lt hj_lt
    (by rw [htake_i, List.take_of_length_le (by simp [η]), heval_u, heval_η])
  have hget_i : η[w₁.length]? = some σ₁ := by
    have hassoc : η = w₁ ++ ([σ₁] ++ (w₂ ++ [σ₂])) := by simp [η, v, u, List.append_assoc]
    rw [hassoc, List.getElem?_append_right (le_refl _)]; simp
  have hget_j : η[v.length]? = some σ₂ := by rw [List.getElem?_append_right (le_refl _)]; simp
  exact (Option.some.inj ((List.getElem?_eq_getElem hi_lt).symm.trans hget_i)).symm.trans
    (h_eq.trans (Option.some.inj ((List.getElem?_eq_getElem hj_lt).symm.trans hget_j)))
/-- Under strict accessibility, a finite $k$-automaton is prefix-transparent iff homogeneous. -/
theorem isPrefixTransparentAutomaton_iff_isHomogeneousAutomaton_of_isStrictlyAccessible [NeZero k]
    [Finite S] {M : TauCeti.DFAO (Fin k) S Δ} (hstrict : IsStrictlyAccessible M) :
    IsPrefixTransparentAutomaton M ↔ IsHomogeneousAutomaton M :=
  ⟨fun h ↦
      isHomogeneousAutomaton_of_isPrefixTransparentAutomaton_of_isStrictlyAccessible h hstrict,
    IsHomogeneousAutomaton.isPrefixTransparentAutomaton⟩

/-- For $k \ge 2$, a finite $k$-automaton `M` is prefix-opaque iff there exist $\sigma_1 \neq
\sigma_2$ in $\Sigma_k$ with $t(i_0, \sigma_1) = t(i_0, \sigma_1 \sigma_2)$. -/
theorem isPrefixOpaqueAutomaton_iff_exists_step_eq {k : ℕ} [NeZero k] (hk : 2 ≤ k) {S Δ : Type*}
    [Finite S] (M : TauCeti.DFAO (Fin k) S Δ) :
    IsPrefixOpaqueAutomaton M ↔ ∃ σ₁ σ₂ : Fin k, σ₁ ≠ σ₂ ∧ M.eval [σ₁] = M.eval [σ₁, σ₂] := by
  rw [isPrefixOpaqueAutomaton_iff_eq_half hk]; constructor
  · intro hop
    have hnot : ¬ IsPrefixTransparentAutomaton M := by
      rw [isPrefixTransparentAutomaton_iff, hop]; norm_num
    have hpow := prefixOpacity_eq_inv_two_pow_shortestInhomogeneousLength M hnot
    rw [hop, ← one_div_pow] at hpow
    have hpow1 : (1 / 2 : ℝ) ^ 1 = (1 / 2 : ℝ) ^ (shortestInhomogeneousLength M hnot - 1) := by
      simpa using hpow
    have hsub1 := pow_right_injective₀ (by norm_num) (by norm_num) hpow1
    have hge2 := two_le_shortestInhomogeneousLength M hnot
    obtain ⟨η, hη_len, hinhom⟩ := exists_inhomogeneousPath_of_shortestInhomogeneousLength M hnot
    obtain ⟨σ₁, σ₂, rfl⟩ : ∃ σ₁ σ₂ : Fin k, η = [σ₁, σ₂] := by
      have hlen2 : η.length = 2 := by omega
      match η, hlen2 with | [σ₁, σ₂], _ => exact ⟨σ₁, σ₂, rfl⟩
    rw [isInhomogeneousPath_iff, isHomogeneousPath_pathFin_iff] at hinhom; push Not at hinhom
    obtain ⟨i, j, hi, hj, heval, hne⟩ := hinhom
    simp only [List.length_cons, List.length_nil] at hi hj
    have hij_ne : i ≠ j := fun h ↦ by subst h; exact hne rfl
    rcases (by omega : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨σ₁, σ₂, by simpa using hne, by simpa using heval⟩
    · exact ⟨σ₁, σ₂, fun h ↦ hne (by simpa using h.symm), by simpa using heval.symm⟩
  · rintro ⟨σ₁, σ₂, hne, heval⟩
    have hinhom : IsInhomogeneousPath (pathFin M [σ₁, σ₂]) := by
      rw [isInhomogeneousPath_iff, isHomogeneousPath_pathFin_iff]
      exact fun hhom ↦ hne (hhom 0 1 (by simp) (by simp) (by simpa using heval))
    have h2 : prefixOpacity M = 1 / (2 : ℝ) ^ (2 - 1) :=
      prefixOpacity_eq_of_shortest_witness M (l := 2)
        (fun η hlt ↦ isHomogeneousPath_pathFin_of_length_le_one M (by omega)) (by simp) hinhom
    norm_num at h2 ⊢; exact h2

/-- Step-function form of the characterization of prefix-opaque finite $k$-automata. -/
theorem isPrefixOpaqueAutomaton_iff_exists_step_step_eq {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    {S Δ : Type*} [Finite S] (M : TauCeti.DFAO (Fin k) S Δ) :
    IsPrefixOpaqueAutomaton M ↔
      ∃ σ₁ σ₂ : Fin k, σ₁ ≠ σ₂ ∧ M.step M.start σ₁ = M.step (M.step M.start σ₁) σ₂ := by
  rw [isPrefixOpaqueAutomaton_iff_exists_step_eq hk M]
  simp [TauCeti.DFAO.eval_eq_evalFrom]

/-! ### Sequence-level prefix opacity and injective-output criterion -/

section SequencePrefixOpacity

variable {k : ℕ} [NeZero k] {S Z : Type*}

/-- For $k \ge 2$ and any $k$-automatic sequence `u`, $\Omega(u) = \Omega(\mathscr{A}_u)$. -/
theorem seqPrefixOpacity_eq_intrinsic (hk : 2 ≤ k) {u : ℕ → Z} (hu : TauCeti.IsAutomatic k u) :
    seqPrefixOpacity k u = prefixOpacity (intrinsicAutomaton k u) := by
  rw [seqPrefixOpacity_def, prefixOpacity_def]
  exact sequenceOpacity_eq_intrinsic hk infPrefixDist_nonneg infPrefixDist_bdd_const hu

/-- For an internal minimal finite $k$-automaton `M` generating `u`, $\Omega(u) = \Omega(M)$. -/
theorem seqPrefixOpacity_eq_of_isInternal_isMinimal (hk : 2 ≤ k)
    {M : TauCeti.DFAO (Fin k) S Z} {u : ℕ → Z} (hInt : IsInternal M u) (hMin : IsMinimal M) :
    seqPrefixOpacity k u = prefixOpacity M := by
  rw [seqPrefixOpacity_def, prefixOpacity_def]
  exact sequenceOpacity_eq_of_isInternal_isMinimal hk infPrefixDist_nonneg
    infPrefixDist_bdd_const hInt hMin

/-- For an internal minimal finite $k$-automaton `M` generating `u`,
$\varpi(u) = 2 \cdot \Omega(M)$. -/
theorem seqPrefixOpacityComplexity_eq_of_isInternal_isMinimal (hk : 2 ≤ k)
    {M : TauCeti.DFAO (Fin k) S Z} {u : ℕ → Z} (hInt : IsInternal M u) (hMin : IsMinimal M) :
    seqPrefixOpacityComplexity k u = 2 * prefixOpacity M := by
  rw [seqPrefixOpacityComplexity_eq_two_mul hk,
    seqPrefixOpacity_eq_of_isInternal_isMinimal hk hInt hMin]

/-- For an internal minimal finite $k$-automaton `M` generating `u`, `u` is prefix-transparent if
and only if `M` is prefix-transparent. -/
theorem isPrefixTransparentSeq_iff_of_isInternal_isMinimal (hk : 2 ≤ k)
    {M : TauCeti.DFAO (Fin k) S Z} {u : ℕ → Z} (hInt : IsInternal M u) (hMin : IsMinimal M) :
    IsPrefixTransparentSeq k u ↔ IsPrefixTransparentAutomaton M := by
  rw [isPrefixTransparentSeq_iff, isPrefixTransparentAutomaton_iff,
    seqPrefixOpacity_eq_of_isInternal_isMinimal hk hInt hMin]

/-- For an internal minimal finite $k$-automaton `M` generating `u`, `u` is prefix-opaque if and
only if `M` is prefix-opaque. -/
theorem isPrefixOpaqueSeq_iff_of_isInternal_isMinimal (hk : 2 ≤ k)
    {M : TauCeti.DFAO (Fin k) S Z} {u : ℕ → Z} (hInt : IsInternal M u) (hMin : IsMinimal M) :
    IsPrefixOpaqueSeq k u ↔ IsPrefixOpaqueAutomaton M := by
  rw [isPrefixOpaqueSeq_iff, isPrefixOpaqueAutomaton_iff,
    seqPrefixOpacity_eq_of_isInternal_isMinimal hk hInt hMin]

/-- If `u` is generated by an internal finite $k$-automaton `M` ($k \ge 2$) with injective output
function, then `u` is prefix-opaque if and only if there exist $\sigma_1 \neq \sigma_2$ in
$\Sigma_k$ such that $u(\sigma_1) = u(\sigma_1 k + \sigma_2)$. -/
theorem isPrefixOpaqueSeq_iff_exists_ne_eq_of_injective_output (hk : 2 ≤ k)
    {M : TauCeti.DFAO (Fin k) S Z} {u : ℕ → Z} (hInt : IsInternal M u)
    (hinj : Function.Injective M.output) :
    IsPrefixOpaqueSeq k u ↔
      ∃ σ₁ σ₂ : Fin k, σ₁ ≠ σ₂ ∧ u (σ₁ : ℕ) = u ((σ₁ : ℕ) * k + (σ₂ : ℕ)) := by
  have : Finite S := ((isInternal_iff M u).mp hInt).1
  have hMin : IsMinimal M := isMinimal_of_injective_output hinj
  rw [isPrefixOpaqueSeq_iff_of_isInternal_isMinimal hk hInt hMin,
    isPrefixOpaqueAutomaton_iff_exists_step_eq hk M]
  refine exists_congr fun σ₁ ↦ exists_congr fun σ₂ ↦ and_congr_right fun _ ↦ ?_
  have hc1 : M.output (M.eval [σ₁]) = u (σ₁ : ℕ) := by
    rw [← TauCeti.DFAO.compute_def, hInt.compute_eq hk, fromDigitsMSB_singleton]
  have hc2 : M.output (M.eval [σ₁, σ₂]) = u ((σ₁ : ℕ) * k + (σ₂ : ℕ)) := by
    rw [← TauCeti.DFAO.compute_def, hInt.compute_eq hk,
      show ([σ₁, σ₂] : List (Fin k)) = [σ₁] ++ [σ₂] from rfl,
      fromDigitsMSB_append_singleton, fromDigitsMSB_singleton, mul_comm]
  exact ⟨fun h ↦ hc1 ▸ hc2 ▸ congrArg M.output h, fun h ↦ hinj (hc1.trans (h.trans hc2.symm))⟩

/-- Specialization of `isPrefixOpaqueSeq_iff_exists_ne_eq_of_injective_output` to an internal
finite $k$-automaton without output (`M.output = id`). -/
theorem isPrefixOpaqueSeq_iff_exists_ne_eq_of_output_id (hk : 2 ≤ k)
    {M : TauCeti.DFAO (Fin k) S S} {u : ℕ → S} (hInt : IsInternal M u) (hid : M.output = id) :
    IsPrefixOpaqueSeq k u ↔
      ∃ σ₁ σ₂ : Fin k, σ₁ ≠ σ₂ ∧ u (σ₁ : ℕ) = u ((σ₁ : ℕ) * k + (σ₂ : ℕ)) :=
  isPrefixOpaqueSeq_iff_exists_ne_eq_of_injective_output hk hInt
    (hid ▸ Function.injective_id)

end SequencePrefixOpacity

end Papers.arxiv_2404_13601
