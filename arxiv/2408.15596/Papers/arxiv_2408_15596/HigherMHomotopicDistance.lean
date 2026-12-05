module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melih İs, İsmet Karaca, "$m-$homotopic
   Distances in Digital Images", arXiv:2408.15596, https://arxiv.org/abs/2408.15596. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2408.15596/README.md.
-/

public import PaperLib.Topology.Digital.Basic
public import PaperLib.Topology.Digital.Homotopy
public import PaperLib.Topology.Digital.HomotopicDistance
public import PaperLib.Topology.Digital.DigitalCircle
public import Papers.arxiv_2408_15596.Defs
public import Papers.arxiv_2408_15596.MHomotopicDistance

/-!
# Higher Digital $m$-Homotopic Distance, Higher $m$-TC, and Fiber $m$-Homotopy Invariance

Formalization of Section 4 (`\label{sec:3}`) of Melih İs and İsmet Karaca,
*"$m$-homotopic Distances in Digital Images"* (`arXiv:2408.15596`), together with
hypothesis-sharpness counterexamples and repaired bounds:

1. **Higher digital $m$-homotopic distance (`\label{subsec:3}`, `\label{def4}`)**:
   permutation and swap symmetry (`digitalHigherMDist_perm`, `digitalHigherMDist_swap`),
   zero-distance characterizations (`digitalHigherMDist_eq_zero_iff`,
   `digitalHigherMDist_eq_zero_iff_chain`), tuple-length monotonicity
   (`digitalHigherMDist_comp_index_le`, `digitalHigherMDist_init_le`), ($m$-)homotopy invariance
   (`digitalHigherMDist_congr_of_digitalMHomotopic`, `digitalHigherMDist_congr`), left/right
   composition inequalities (`digitalHigherMDist_comp_left_le`, `digitalHigherMDist_comp_right_le`),
   comparison $\mathrm{D}_m \le \mathrm{D}$ (`digitalHigherMDist_le_digitalHigherDist`), and
   codomain/domain adjacency-dominance inequalities
   (`digitalHigherMDist_le_of_digitalDominates_right`,
   `digitalHigherMDist_le_of_digitalDominates_left`) contrasted with $Q_4 = [0, 1]_{\mathbb{Z}}^2$
   at $m = 2$ (`not_digitalHigherMDist_le_of_digitalDominates_right_top`).
2. **Higher digital $m$-topological complexity and invariance (`\label{subsec:4}`)**:
   arity monotonicity of $n\text{-}\mathrm{TC}^m$ for $n \ge 2$ (`digitalHigherMTC_mono`),
   upper bounds $\mathrm{D}_m(h_1, \dots, h_n) \le n\text{-}\mathrm{TC}^m(B, \lambda)$
   (`digitalHigherMDist_le_digitalHigherMTC`) and $\mathrm{D}_m(h_1, \dots, h_n) \le
   \mathrm{cat}_m(A, \kappa)$ into preconnected targets (`digitalHigherMDist_le_digitalMCat`),
   higher sectional map $m$-complexity (`digitalHigherMapMTC`) and its fibration identity,
   comparison with classical higher topological complexity
   (`digitalDomHigherMapMTC_le_digitalDomHigherMapTC`,
   `digitalHigherMTC_le_digitalHigherTC`), homotopy-commutative square invariance
   (`digitalHigherMDist_eq_of_digitalMHomotopyEquiv`,
   `digitalHigherMDist_eq_of_digitalHomotopyEquiv`),
   homotopy invariance of $\mathrm{cat}_m$, $\mathrm{TC}^m$, and $n\text{-}\mathrm{TC}^m$, and
   digital fiber $m$-homotopy invariance of $n\text{-}\mathrm{TC}^m$
   (`DigitalFiberMHomotopyEquiv.digitalHigherMTC_eq`).

## Main declarations

- **Section 4.1 (`\label{subsec:3}`)**: `digitalHigherMDist_perm`, `digitalHigherMDist_swap`,
  `digitalHigherMDist_eq_zero_iff`, `digitalHigherMDist_eq_zero_iff_chain`,
  `digitalHigherMDist_comp_index_le`, `digitalHigherMDist_init_le`,
  `digitalHigherMDist_congr_of_digitalMHomotopic`, `digitalHigherMDist_congr`,
  `digitalHigherMDist_comp_left_le_of_digitalMHomotopic`, `digitalHigherMDist_comp_left_le`,
  `digitalHigherMDist_comp_right_le_of_digitalMHomotopic`, `digitalHigherMDist_comp_right_le`,
  `digitalHigherMDist_le_digitalHigherDist`,
  `digitalHigherMDist_le_of_digitalDominates_right`,
  `not_digitalHigherMDist_le_of_digitalDominates_right_top`,
  `digitalHigherMDist_le_of_digitalDominates_left`.
- **Section 4.2 (`\label{subsec:4}`)**: `digitalHigherMTC_mono`, `digitalHigherMTC_le_succ`,
  `not_digitalHigherMTC_one_le_two_of_digitalContractible`,
  `not_digitalHigherMTC_one_le_two_digitalIntervalGraph`,
  `digitalHigherMDist_le_digitalHigherMTC`, `digitalHigherMDist_le_digitalMCat`,
  `HasDigitalHigherMapMTCSectionOn`, `HasDigitalHigherMapMTCCover`, `digitalHigherMapMTC`,
  `digitalHigherMapMTC_eq_digitalHigherMDist_of_isDigitalFibration`,
  `digitalDomHigherMapMTC_le_digitalDomHigherMapTC`, `digitalHigherMTC_le_digitalHigherTC`,
  `digitalHigherMDist_eq_of_digitalMHomotopyEquiv`,
  `digitalHigherMDist_eq_of_digitalHomotopyEquiv`,
  `DigitalMHomotopyEquiv.digitalMCat_eq`, `DigitalHomotopyEquiv.digitalMCat_eq`,
  `DigitalMHomotopyEquiv.digitalMapMCat_eq`, `DigitalHomotopyEquiv.digitalMapMCat_eq`,
  `DigitalMHomotopyEquiv.digitalMTC_eq`, `DigitalHomotopyEquiv.digitalMTC_eq`,
  `DigitalHomotopyEquiv.digitalMapMTC_eq_of_isDigitalFibration`,
  `DigitalHomotopyEquiv.digitalDomMapMTC_eq`,
  `DigitalMHomotopyEquiv.digitalHigherMTC_eq`, `DigitalHomotopyEquiv.digitalHigherMTC_eq`,
  `DigitalFiberMHomotopyEquiv.digitalHigherMTC_eq`,
  `DigitalFiberMHomotopyEquiv.digitalDomHigherMapMTC_eq`.

## Source correspondence

`main.tex` (`arXiv:2408.15596`):
- `\label{subsec:3}`, `\label{def4}` (Section 4.1): `digitalHigherMDist_perm`,
  `digitalHigherMDist_swap`, `digitalHigherMDist_eq_zero_iff`,
  `digitalHigherMDist_eq_zero_iff_chain`, `digitalHigherMDist_comp_index_le`,
  `digitalHigherMDist_init_le`, `digitalHigherMDist_congr_of_digitalMHomotopic`,
  `digitalHigherMDist_congr`, `digitalHigherMDist_comp_left_le`,
  `digitalHigherMDist_comp_right_le`, `digitalHigherMDist_le_digitalHigherDist`,
  `digitalHigherMDist_le_of_digitalDominates_right`,
  `not_digitalHigherMDist_le_of_digitalDominates_right_top`,
  `digitalHigherMDist_le_of_digitalDominates_left`.
- `\label{subsec:4}` (Section 4.2): `digitalHigherMTC_mono`, `digitalHigherMTC_le_succ`,
  `not_digitalHigherMTC_one_le_two_of_digitalContractible`,
  `not_digitalHigherMTC_one_le_two_digitalIntervalGraph`,
  `digitalHigherMDist_le_digitalHigherMTC`, `digitalHigherMDist_le_digitalMCat`,
  `HasDigitalHigherMapMTCSectionOn`, `HasDigitalHigherMapMTCCover`, `digitalHigherMapMTC`,
  `digitalHigherMapMTC_eq_digitalHigherMDist_of_isDigitalFibration`,
  `digitalDomHigherMapMTC_le_digitalDomHigherMapTC`, `digitalHigherMTC_le_digitalHigherTC`,
  `digitalHigherMDist_eq_of_digitalMHomotopyEquiv`,
  `digitalHigherMDist_eq_of_digitalHomotopyEquiv`,
  `DigitalHomotopyEquiv.digitalMCat_eq`, `DigitalHomotopyEquiv.digitalMapMCat_eq`,
  `DigitalHomotopyEquiv.digitalMTC_eq`,
  `DigitalHomotopyEquiv.digitalMapMTC_eq_of_isDigitalFibration`,
  `DigitalHomotopyEquiv.digitalHigherMTC_eq`,
  `DigitalFiberMHomotopyEquiv.digitalHigherMTC_eq`,
  `DigitalFiberMHomotopyEquiv.digitalDomHigherMapMTC_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2408_15596

open SimpleGraph SimpleGraph.Digital PaperLib.SimpleGraph.Digital

/-! ### 0. Private Helpers -/

section PrivateHelpers

private lemma finOne_iUnion_eq_univ' {α : Type*} {X : Fin 1 → Set α}
    (hcov : (⋃ j, X j) = Set.univ) : X 0 = Set.univ := by
  ext a
  simp only [Set.mem_univ, iff_true]
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ a)
  rwa [Subsingleton.elim j 0] at hj

private lemma digitalMHomotopic_of_induce_eq_univ' {m : ℕ} {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} {S : Set A} (hS : S = Set.univ) {h k : A → B}
    (H : DigitalMHomotopic m (κ.induce S) μ (fun x ↦ h x.1) (fun x ↦ k x.1)) :
    DigitalMHomotopic m κ μ h k :=
  H.comp_right ((digitalContinuous_id κ).subtypeMk fun _ ↦ hS ▸ Set.mem_univ _)

private lemma digitalMHomotopic_chain_of_adj {m n : ℕ} {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} {h : Fin n → A → B} (hh : ∀ i, DigitalContinuous κ μ (h i))
    (hadj : ∀ (i : Fin n) (hi : i.1 + 1 < n), DigitalMHomotopic m κ μ (h i) (h ⟨i.1 + 1, hi⟩)) :
    ∀ i₁ i₂ : Fin n, DigitalMHomotopic m κ μ (h i₁) (h i₂) :=
  (digitalMHomotopic_forall_iff_chain hh).mpr hadj

end PrivateHelpers

/-! ### 1. Digital Higher $m$-Homotopic Distance (Section 4.1) -/

section HigherMHomotopicDistance

/-- Index-map monotonicity of `digitalHigherMDist`: pre-composing the tuple index by any
`f : Fin k → Fin n` cannot increase `digitalHigherMDist`. -/
theorem digitalHigherMDist_comp_index_le (m : ℕ) {A B : Type*} (κ : SimpleGraph A)
    (μ : SimpleGraph B) {n k : ℕ} (h : Fin n → A → B) (f : Fin k → Fin n) :
    digitalHigherMDist m κ μ (fun j ↦ h (f j)) ≤ digitalHigherMDist m κ μ h :=
  le_digitalHigherMDist_iff.mpr fun _ ⟨X, huniv, hX⟩ ↦
    digitalHigherMDist_le_coe_iff.mpr ⟨X, huniv, fun r j₁ j₂ ↦ hX r (f j₁) (f j₂)⟩

/-- Tuple-length monotonicity of `digitalHigherMDist`: dropping the last entry `Fin.init h`
cannot increase `digitalHigherMDist`. -/
theorem digitalHigherMDist_init_le (m : ℕ) {A B : Type*} (κ : SimpleGraph A) (μ : SimpleGraph B)
    {n : ℕ} (h : Fin (n + 1) → A → B) :
    digitalHigherMDist m κ μ (Fin.init h) ≤ digitalHigherMDist m κ μ h :=
  digitalHigherMDist_comp_index_le m κ μ h Fin.castSucc

/-- Permutation invariance of `digitalHigherMDist`: re-indexing `h : Fin n → A → B` by any
permutation `σ : Equiv.Perm (Fin n)` preserves `digitalHigherMDist`. -/
theorem digitalHigherMDist_perm (m : ℕ) {A B : Type*} (κ : SimpleGraph A) (μ : SimpleGraph B)
    {n : ℕ} (h : Fin n → A → B) (σ : Equiv.Perm (Fin n)) :
    digitalHigherMDist m κ μ (fun i ↦ h (σ i)) = digitalHigherMDist m κ μ h := by
  refine le_antisymm (digitalHigherMDist_comp_index_le m κ μ h σ) ?_
  have hback : h = fun i ↦ (fun j ↦ h (σ j)) (σ.symm i) :=
    funext fun i ↦ by simp
  calc digitalHigherMDist m κ μ h
      = digitalHigherMDist m κ μ (fun i ↦ (fun j ↦ h (σ j)) (σ.symm i)) := by rw [← hback]
    _ ≤ digitalHigherMDist m κ μ (fun j ↦ h (σ j)) :=
        digitalHigherMDist_comp_index_le m κ μ (fun j ↦ h (σ j)) σ.symm

/-- Transposition invariance of `digitalHigherMDist`: swapping any two tuple indices `i, j`
preserves `digitalHigherMDist`. -/
theorem digitalHigherMDist_swap (m : ℕ) {A B : Type*} (κ : SimpleGraph A) (μ : SimpleGraph B)
    {n : ℕ} (h : Fin n → A → B) (i j : Fin n) :
    digitalHigherMDist m κ μ (fun r ↦ h (Equiv.swap i j r)) = digitalHigherMDist m κ μ h :=
  digitalHigherMDist_perm m κ μ h (Equiv.swap i j)

/-- Zero characterization of `digitalHigherMDist`: `digitalHigherMDist m κ μ h = 0` iff all pairs
`h i₁, h i₂` are digitally $(\kappa, \mu)$-$m$-homotopic. -/
theorem digitalHigherMDist_eq_zero_iff (m : ℕ) {A B : Type*} (κ : SimpleGraph A) (μ : SimpleGraph B)
    {n : ℕ} (h : Fin n → A → B) :
    digitalHigherMDist m κ μ h = 0 ↔ ∀ i₁ i₂ : Fin n, DigitalMHomotopic m κ μ (h i₁) (h i₂) := by
  rw [← nonpos_iff_eq_zero, show (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) from rfl,
    digitalHigherMDist_le_coe_iff, hasDigitalHigherMDistCover_iff]
  refine ⟨fun ⟨X, hcov, hX⟩ i₁ i₂ ↦
    digitalMHomotopic_of_induce_eq_univ' (finOne_iUnion_eq_univ' hcov) (hX 0 i₁ i₂),
    fun hall ↦ ⟨fun _ ↦ Set.univ, Set.iUnion_const Set.univ,
      fun _ i₁ i₂ ↦ (hall i₁ i₂).restrict Set.univ⟩⟩

/-- Adjacent-step zero characterization of `digitalHigherMDist` for digitally continuous maps
`h : Fin n → A → B`: `digitalHigherMDist m κ μ h = 0` iff `h i` is digitally $m$-homotopic to
`h (i + 1)` for every `i + 1 < n`. -/
theorem digitalHigherMDist_eq_zero_iff_chain (m : ℕ) {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} {n : ℕ} {h : Fin n → A → B} (hh : ∀ i, DigitalContinuous κ μ (h i)) :
    digitalHigherMDist m κ μ h = 0 ↔
      ∀ (i : Fin n) (hi : i.1 + 1 < n), DigitalMHomotopic m κ μ (h i) (h ⟨i.1 + 1, hi⟩) := by
  rw [digitalHigherMDist_eq_zero_iff, digitalMHomotopic_forall_iff_chain hh]

/-- Digital $m$-homotopy invariance of `digitalHigherMDist`: replacing each `h i` by a digitally
$(\kappa, \mu)$-$m$-homotopic map `k i` preserves `digitalHigherMDist`. -/
theorem digitalHigherMDist_congr_of_digitalMHomotopic (m : ℕ) {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} {n : ℕ} {h k : Fin n → A → B}
    (hhk : ∀ i, DigitalMHomotopic m κ μ (h i) (k i)) :
    digitalHigherMDist m κ μ h = digitalHigherMDist m κ μ k := by
  have hle : ∀ {f g : Fin n → A → B}, (∀ i, DigitalMHomotopic m κ μ (f i) (g i)) →
      digitalHigherMDist m κ μ g ≤ digitalHigherMDist m κ μ f :=
    fun H ↦ le_digitalHigherMDist_iff.mpr fun _ ⟨X, huniv, hX⟩ ↦
      digitalHigherMDist_le_coe_iff.mpr ⟨X, huniv, fun j i₁ i₂ ↦
        ((H i₁).symm.restrict (X j)).trans ((hX j i₁ i₂).trans ((H i₂).restrict (X j)))⟩
  exact le_antisymm (hle fun i ↦ (hhk i).symm) (hle hhk)

/-- Digital homotopy invariance of `digitalHigherMDist`: if `h i ≃ k i` for every `i : Fin n`,
then `digitalHigherMDist m κ μ h = digitalHigherMDist m κ μ k`. -/
theorem digitalHigherMDist_congr (m : ℕ) {A B : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B}
    {n : ℕ} {h k : Fin n → A → B} (hhk : ∀ i, DigitalHomotopic κ μ (h i) (k i)) :
    digitalHigherMDist m κ μ h = digitalHigherMDist m κ μ k :=
  digitalHigherMDist_congr_of_digitalMHomotopic m
    fun i ↦ digitalMHomotopic_of_digitalHomotopic (hhk i)

/-- Left composition inequality for `digitalHigherMDist` under pairwise digital $m$-homotopy
of the post-composed family `α : Fin n → B → C`. -/
theorem digitalHigherMDist_comp_left_le_of_digitalMHomotopic (m : ℕ) {A B C : Type*}
    {κ : SimpleGraph A} {μ : SimpleGraph B} {ν : SimpleGraph C} {n : ℕ} {h : Fin n → A → B}
    {α : Fin n → B → C} (hα : ∀ i, DigitalContinuous μ ν (α i))
    (hαhom : ∀ i₁ i₂ : Fin n, DigitalMHomotopic m μ ν (α i₁) (α i₂)) :
    digitalHigherMDist m κ ν (fun i ↦ α i ∘ h i) ≤ digitalHigherMDist m κ μ h := by
  refine le_digitalHigherMDist_iff.mpr fun _ ⟨X, huniv, hX⟩ ↦
    digitalHigherMDist_le_coe_iff.mpr ⟨X, huniv, fun j i₁ i₂ ↦ ?_⟩
  have h1 : DigitalMHomotopic m (κ.induce (X j)) ν
      (fun x ↦ α i₁ (h i₁ x.1)) (fun x ↦ α i₁ (h i₂ x.1)) :=
    (hX j i₁ i₂).comp_left (hα i₁)
  have h2 : DigitalMHomotopic m (κ.induce (X j)) ν
      (fun x ↦ α i₁ (h i₂ x.1)) (fun x ↦ α i₂ (h i₂ x.1)) :=
    fun P p hp1 hpm φ hφ ↦ hαhom i₁ i₂ P p hp1 hpm (fun u ↦ h i₂ (φ u).1)
      (by
        obtain ⟨z, K, hK, _, hz⟩ := hX j i₁ i₂ P p hp1 hpm φ hφ
        exact fun u v huv ↦ by
          have hzu : h i₂ (φ u).1 = K (u, digitalIntervalEnd z) := (hz u).symm
          have hzv : h i₂ (φ v).1 = K (v, digitalIntervalEnd z) := (hz v).symm
          dsimp only
          rw [hzu, hzv]
          exact hK ⟨fun h ↦ huv.ne (Prod.mk.inj h).1, Or.inr huv, Or.inl rfl⟩)
  exact h1.trans h2

/-- Left composition inequality for `digitalHigherMDist` (Proposition 4.2(i)): if
`α_i ≃ α_{i+1}` for all `i + 1 < n`, then
`digitalHigherMDist m κ ν (fun i ↦ α i ∘ h i) ≤ digitalHigherMDist m κ μ h`. -/
theorem digitalHigherMDist_comp_left_le (m : ℕ) {A B C : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} {ν : SimpleGraph C} {n : ℕ} {h : Fin n → A → B}
    {α : Fin n → B → C} (hα : ∀ i, DigitalContinuous μ ν (α i))
    (hαadj : ∀ (i : Fin n) (hi : i.1 + 1 < n), DigitalHomotopic μ ν (α i) (α ⟨i.1 + 1, hi⟩)) :
    digitalHigherMDist m κ ν (fun i ↦ α i ∘ h i) ≤ digitalHigherMDist m κ μ h :=
  digitalHigherMDist_comp_left_le_of_digitalMHomotopic m hα
    (digitalMHomotopic_chain_of_adj hα
      fun i hi ↦ digitalMHomotopic_of_digitalHomotopic (hαadj i hi))

/-- Right composition inequality for `digitalHigherMDist` under pairwise digital $m$-homotopy
of the pre-composed family `β : Fin n → C → A`. -/
theorem digitalHigherMDist_comp_right_le_of_digitalMHomotopic (m : ℕ) {A B C : Type*}
    {κ : SimpleGraph A} {μ : SimpleGraph B} {ν : SimpleGraph C} {n : ℕ}
    {h : Fin n → A → B} (hh : ∀ i, DigitalContinuous κ μ (h i))
    {β : Fin n → C → A} (hβ : ∀ i, DigitalContinuous ν κ (β i))
    (hβhom : ∀ i₁ i₂ : Fin n, DigitalMHomotopic m ν κ (β i₁) (β i₂)) :
    digitalHigherMDist m ν μ (fun i ↦ h i ∘ β i) ≤ digitalHigherMDist m κ μ h := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hz : digitalHigherMDist m ν μ (fun i : Fin 0 ↦ h i ∘ β i) = 0 :=
      (digitalHigherMDist_eq_zero_iff m ν μ _).mpr fun i₁ ↦ Fin.elim0 i₁
    rw [hz]
    exact bot_le
  · let i₀ : Fin n := ⟨0, hn⟩
    have hcongr : digitalHigherMDist m ν μ (fun i ↦ h i ∘ β i) =
        digitalHigherMDist m ν μ (fun i ↦ h i ∘ β i₀) :=
      digitalHigherMDist_congr_of_digitalMHomotopic m fun i ↦ (hβhom i i₀).comp_left (hh i)
    rw [hcongr]
    refine le_digitalHigherMDist_iff.mpr fun _ ⟨X, huniv, hX⟩ ↦
      digitalHigherMDist_le_coe_iff.mpr ⟨fun j ↦ β i₀ ⁻¹' X j, ?_, fun j i₁ i₂ ↦ ?_⟩
    · rw [← Set.preimage_iUnion, huniv, Set.preimage_univ]
    · exact (hX j i₁ i₂).comp_right
        (((hβ i₀).restrict (β i₀ ⁻¹' X j)).subtypeMk fun c ↦ c.2)

/-- Right composition inequality for `digitalHigherMDist` (Proposition 4.2(ii)): if
`β_i ≃ β_{i+1}` for all `i + 1 < n`, then
`digitalHigherMDist m ν μ (fun i ↦ h i ∘ β i) ≤ digitalHigherMDist m κ μ h`. -/
theorem digitalHigherMDist_comp_right_le (m : ℕ) {A B C : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} {ν : SimpleGraph C} {n : ℕ}
    {h : Fin n → A → B} (hh : ∀ i, DigitalContinuous κ μ (h i))
    {β : Fin n → C → A} (hβ : ∀ i, DigitalContinuous ν κ (β i))
    (hβadj : ∀ (i : Fin n) (hi : i.1 + 1 < n), DigitalHomotopic ν κ (β i) (β ⟨i.1 + 1, hi⟩)) :
    digitalHigherMDist m ν μ (fun i ↦ h i ∘ β i) ≤ digitalHigherMDist m κ μ h :=
  digitalHigherMDist_comp_right_le_of_digitalMHomotopic m hh hβ
    (digitalMHomotopic_chain_of_adj hβ
      fun i hi ↦ digitalMHomotopic_of_digitalHomotopic (hβadj i hi))

/-- Higher digital $m$-homotopic distance never exceeds classical higher digital homotopic
distance: `digitalHigherMDist m κ μ h ≤ digitalHigherDist κ μ h` (Theorem 4.3). -/
theorem digitalHigherMDist_le_digitalHigherDist (m : ℕ) {A B : Type*} (κ : SimpleGraph A)
    (μ : SimpleGraph B) {n : ℕ} (h : Fin n → A → B) :
    digitalHigherMDist m κ μ h ≤ digitalHigherDist κ μ h := by
  rw [digitalHigherDist_def, le_sInf_iff, Set.forall_mem_image]
  rintro _ ⟨X, huniv, hX⟩
  exact digitalHigherMDist_le_coe_iff.mpr
    ⟨X, huniv, fun j i₁ i₂ ↦ digitalMHomotopic_of_digitalHomotopic (hX j i₁ i₂)⟩

/-- Codomain dominance monotonicity for `digitalHigherMDist` (Proposition 4.4, repaired at the
coarsest codomain adjacency): if `λ_top` dominates `λ_*` and every `λ l` dominates `λ_*`, with
`h l ≃_{κ, λ l} k l`, then `digitalHigherMDist m κ lamStar h ≤ digitalHigherMDist m κ lamTop k`. -/
theorem digitalHigherMDist_le_of_digitalDominates_right (m : ℕ) {A B : Type*} {κ : SimpleGraph A}
    {n : ℕ} {lam : Fin n → SimpleGraph B} {lamStar lamTop : SimpleGraph B}
    (hdomStar : ∀ l : Fin n, DigitalDominates (lam l) lamStar)
    (hdomTop : DigitalDominates lamTop lamStar)
    {h k : Fin n → A → B} (hhom : ∀ l : Fin n, DigitalHomotopic κ (lam l) (h l) (k l)) :
    digitalHigherMDist m κ lamStar h ≤ digitalHigherMDist m κ lamTop k := by
  refine le_digitalHigherMDist_iff.mpr fun _ ⟨X, huniv, hX⟩ ↦
    digitalHigherMDist_le_coe_iff.mpr ⟨X, huniv, fun j i₁ i₂ ↦ ?_⟩
  have h1 : DigitalMHomotopic m (κ.induce (X j)) lamStar
      (fun x ↦ h i₁ x.1) (fun x ↦ k i₁ x.1) :=
    (digitalMHomotopic_of_digitalHomotopic
      ((hhom i₁).of_digitalDominates_right (hdomStar i₁))).restrict (X j)
  have h2 : DigitalMHomotopic m (κ.induce (X j)) lamStar
      (fun x ↦ k i₁ x.1) (fun x ↦ k i₂ x.1) :=
    (hX j i₁ i₂).of_digitalDominates_right hdomTop
  have h3 : DigitalMHomotopic m (κ.induce (X j)) lamStar
      (fun x ↦ k i₂ x.1) (fun x ↦ h i₂ x.1) :=
    (digitalMHomotopic_of_digitalHomotopic
      ((hhom i₂).symm.of_digitalDominates_right (hdomStar i₂))).restrict (X j)
  exact h1.trans (h2.trans h3)

/-- Counterexample showing that Proposition 4.4 fails if the finest codomain adjacency `λ_n` is
used on the left-hand side instead of the coarsest `λ_1`: on `Q_4 = [0, 1]_ℤ^2` with `m = 2`,
`n = 2`, `lam 0 = c_2`, `lam 1 = c_1` (`lam 1 ≥_d lam 0`), `h = ![id, const (0, 0)]`, and
`k = ![const (0, 0), const (0, 0)]`, we have `h l ≃_{c_1, lam l} k l` for `l = 0, 1`, yet
`digitalHigherMDist 2 c_1 (lam 1) h ≥ 1 > 0 = digitalHigherMDist 2 c_1 (lam 1) k`. -/
theorem not_digitalHigherMDist_le_of_digitalDominates_right_top :
    let lam : Fin 2 → SimpleGraph ↥(digitalUnitSquare : Set (Fin 2 → ℤ)) :=
      ![digitalUnitSquareC2Graph, digitalUnitSquareC1Graph]
    let h : Fin 2 → ↥(digitalUnitSquare : Set (Fin 2 → ℤ)) →
      ↥(digitalUnitSquare : Set (Fin 2 → ℤ)) :=
      ![id, Function.const _ digitalUnitSquareOrigin]
    let k : Fin 2 → ↥(digitalUnitSquare : Set (Fin 2 → ℤ)) →
      ↥(digitalUnitSquare : Set (Fin 2 → ℤ)) :=
      ![Function.const _ digitalUnitSquareOrigin, Function.const _ digitalUnitSquareOrigin]
    DigitalDominates (lam 1) (lam 0) ∧
      (∀ l : Fin 2, DigitalHomotopic digitalUnitSquareC1Graph (lam l) (h l) (k l)) ∧
      digitalHigherMDist 2 digitalUnitSquareC1Graph (lam 1) k = 0 ∧
      1 ≤ digitalHigherMDist 2 digitalUnitSquareC1Graph (lam 1) h ∧
      ¬ digitalHigherMDist 2 digitalUnitSquareC1Graph (lam 1) h ≤
        digitalHigherMDist 2 digitalUnitSquareC1Graph (lam 1) k := by
  intro lam h k
  have hdom : DigitalDominates (lam 1) (lam 0) := by
    intro u v huv
    exact (digitalDominates_kongAdj_of_le (r := 2) (by decide : 1 ≤ 2)) huv
  have hhom : ∀ l : Fin 2, DigitalHomotopic digitalUnitSquareC1Graph (lam l) (h l) (k l) := by
    intro l
    fin_cases l
    · exact digitalHomotopic_id_const_digitalUnitSquareC2.of_digitalDominates_left hdom
    · exact DigitalHomotopic.refl
        (digitalContinuous_const digitalUnitSquareC1Graph digitalUnitSquareC1Graph
          digitalUnitSquareOrigin)
  have hk0 : digitalHigherMDist 2 digitalUnitSquareC1Graph (lam 1) k = 0 := by
    rw [digitalHigherMDist_eq_zero_iff]
    intro i₁ i₂
    fin_cases i₁ <;> fin_cases i₂ <;>
      exact DigitalMHomotopic.refl
        (digitalContinuous_const digitalUnitSquareC1Graph digitalUnitSquareC1Graph
          digitalUnitSquareOrigin)
  have hh1 : 1 ≤ digitalHigherMDist 2 digitalUnitSquareC1Graph (lam 1) h := by
    rw [le_digitalHigherMDist_iff]
    intro q hq
    rcases Nat.eq_zero_or_pos q with rfl | hpos
    · have hz : digitalHigherMDist 2 digitalUnitSquareC1Graph (lam 1) h = 0 :=
        le_antisymm (digitalHigherMDist_le_coe_iff.mpr hq) bot_le
      have hm := (digitalHigherMDist_eq_zero_iff 2 digitalUnitSquareC1Graph (lam 1) h).mp hz 0 1
      have hprobe := (hm digitalUnitSquare 1 le_rfl (by decide) id
        (digitalContinuous_id digitalUnitSquareC1Graph)).comp_right
        (digitalContinuous_id digitalUnitSquareC1Graph)
      exact False.elim
        (not_digitalHomotopic_id_const_digitalUnitSquareC1 digitalUnitSquareOrigin hprobe)
    · exact_mod_cast hpos
  refine ⟨hdom, hhom, hk0, hh1, ?_⟩
  rw [hk0]
  exact not_le_of_gt (lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1) hh1)

/-- Domain dominance monotonicity for `digitalHigherMDist` (Proposition 4.5): if
`κ_{n-1} ≥_d … ≥_d κ_0` (`antitone` on `Fin n`) and `h l ≃_{κ l, μ} k l` for each `l`, then for
every `i : Fin n`, `digitalHigherMDist m (κ ⟨n - 1, _⟩) μ k ≤ digitalHigherMDist m (κ i) μ h`. -/
theorem digitalHigherMDist_le_of_digitalDominates_left (m : ℕ) {A B : Type*} {n : ℕ}
    {kap : Fin n → SimpleGraph A} {μ : SimpleGraph B}
    (hanti : ∀ {i₁ i₂ : Fin n}, i₁ ≤ i₂ → DigitalDominates (kap i₂) (kap i₁))
    {h k : Fin n → A → B} (hhom : ∀ l : Fin n, DigitalHomotopic (kap l) μ (h l) (k l))
    (i : Fin n) :
    digitalHigherMDist m (kap ⟨n - 1, Nat.sub_lt (Fin.pos i) Nat.one_pos⟩) μ k ≤
      digitalHigherMDist m (kap i) μ h := by
  let topIdx : Fin n := ⟨n - 1, Nat.sub_lt (Fin.pos i) Nat.one_pos⟩
  have htop_ge : ∀ l : Fin n, l ≤ topIdx := fun l ↦ Nat.le_sub_one_of_lt l.2
  refine le_digitalHigherMDist_iff.mpr fun _ ⟨X, huniv, hX⟩ ↦
    digitalHigherMDist_le_coe_iff.mpr ⟨X, huniv, fun j i₁ i₂ ↦ ?_⟩
  have h1 : DigitalMHomotopic m ((kap topIdx).induce (X j)) μ
      (fun x ↦ k i₁ x.1) (fun x ↦ h i₁ x.1) :=
    (digitalMHomotopic_of_digitalHomotopic
      ((hhom i₁).symm.of_digitalDominates_left (hanti (htop_ge i₁)))).restrict (X j)
  have h2 : DigitalMHomotopic m ((kap topIdx).induce (X j)) μ
      (fun x ↦ h i₁ x.1) (fun x ↦ h i₂ x.1) :=
    (hX j i₁ i₂).of_digitalDominates_left fun u v huv ↦ hanti (htop_ge i) huv
  have h3 : DigitalMHomotopic m ((kap topIdx).induce (X j)) μ
      (fun x ↦ h i₂ x.1) (fun x ↦ k i₂ x.1) :=
    (digitalMHomotopic_of_digitalHomotopic
      ((hhom i₂).of_digitalDominates_left (hanti (htop_ge i₂)))).restrict (X j)
  exact h1.trans (h2.trans h3)

end HigherMHomotopicDistance

/-! ### 2. Higher Digital $m$-TC, Sectional Map $m$-TC, and Invariance (Section 4.2) -/

section HigherMTCAndInvariance

/-- Arity monotonicity of higher digital $m$-topological complexity for `2 ≤ n₁ ≤ n₂`:
`digitalHigherMTC m n₁ κ ≤ digitalHigherMTC m n₂ κ`. -/
theorem digitalHigherMTC_mono (m : ℕ) {A : Type*} (κ : SimpleGraph A) {n₁ n₂ : ℕ}
    (hn₁ : 2 ≤ n₁) (hn : n₁ ≤ n₂) :
    digitalHigherMTC m n₁ κ ≤ digitalHigherMTC m n₂ κ := by
  have hne₁ : n₁ ≠ 1 := by omega
  have hne₂ : n₂ ≠ 1 := by omega
  rw [digitalHigherMTC_of_ne_one κ hne₁, digitalHigherMTC_of_ne_one κ hne₂]
  rcases isEmpty_or_nonempty A with hA | hA
  · have h0 : digitalHigherMDist m (strongPi fun _ : Fin n₁ ↦ κ) κ (fun i x ↦ x i) = 0 :=
      (digitalHigherMDist_eq_zero_iff m _ _ _).mpr fun i₁ _ P _ _ _ φ _ ↦ by
        have _ : IsEmpty ↥(P : Set (Fin m → ℤ)) := ⟨fun u ↦ hA.elim (φ u i₁)⟩
        exact digitalHomotopic_of_isEmpty
    rw [h0]
    exact bot_le
  · obtain ⟨a₀⟩ := hA
    let pad : (Fin n₁ → A) → (Fin n₂ → A) := fun x j ↦
      if hj : j.1 < n₁ then x ⟨j.1, hj⟩ else a₀
    have hpad : DigitalContinuous (strongPi fun _ : Fin n₁ ↦ κ) (strongPi fun _ : Fin n₂ ↦ κ)
        pad := by
      refine digitalContinuous_piMk fun j ↦ ?_
      by_cases hj : j.1 < n₁
      · have heq : (fun x : Fin n₁ → A ↦ pad x j) = fun x ↦ x ⟨j.1, hj⟩ :=
          funext fun x ↦ dite_eq_left hj
        rw [heq]
        exact digitalContinuous_piEval (fun _ : Fin n₁ ↦ κ) ⟨j.1, hj⟩
      · have heq : (fun x : Fin n₁ → A ↦ pad x j) = Function.const _ a₀ :=
          funext fun x ↦ dite_eq_right hj
        rw [heq]
        exact digitalContinuous_const _ κ a₀
    have hcomp : (fun (i : Fin n₁) (x : Fin n₁ → A) ↦ x i) =
        fun i ↦ (fun x : Fin n₂ → A ↦ x (Fin.castLE hn i)) ∘ pad := by
      ext i x
      simp [pad, i.2]
    calc digitalHigherMDist m (strongPi fun _ : Fin n₁ ↦ κ) κ (fun i x ↦ x i)
        = digitalHigherMDist m (strongPi fun _ : Fin n₁ ↦ κ) κ
            (fun i ↦ (fun x : Fin n₂ → A ↦ x (Fin.castLE hn i)) ∘ pad) := by rw [hcomp]
      _ ≤ digitalHigherMDist m (strongPi fun _ : Fin n₂ ↦ κ) κ
            (fun i : Fin n₁ ↦ fun x : Fin n₂ → A ↦ x (Fin.castLE hn i)) :=
          digitalHigherMDist_comp_right_le m
            (fun i ↦ digitalContinuous_piEval _ (Fin.castLE hn i))
            (fun _ ↦ hpad) (fun _ _ ↦ DigitalHomotopic.refl hpad)
      _ ≤ digitalHigherMDist m (strongPi fun _ : Fin n₂ ↦ κ) κ
            (fun (j : Fin n₂) (x : Fin n₂ → A) ↦ x j) :=
          digitalHigherMDist_comp_index_le m _ κ
            (fun (j : Fin n₂) (x : Fin n₂ → A) ↦ x j) (Fin.castLE hn)

/-- Stepwise arity monotonicity `digitalHigherMTC m n κ ≤ digitalHigherMTC m (n + 1) κ` for
`2 ≤ n`. -/
theorem digitalHigherMTC_le_succ (m : ℕ) {A : Type*} (κ : SimpleGraph A) {n : ℕ} (hn : 2 ≤ n) :
    digitalHigherMTC m n κ ≤ digitalHigherMTC m (n + 1) κ :=
  digitalHigherMTC_mono m κ hn (Nat.le_succ n)

/-- Counterexample showing that arity monotonicity
`digitalHigherMTC m n κ ≤ digitalHigherMTC m (n + 1) κ` cannot be extended to `n = 1`: on any
digitally contractible digital image `(A, κ)`, `digitalHigherMTC m 1 κ = 1` whereas
`digitalHigherMTC m 2 κ = 0`. -/
theorem not_digitalHigherMTC_one_le_two_of_digitalContractible (m : ℕ) {A : Type*}
    {κ : SimpleGraph A} (hc : DigitalContractible κ) :
    digitalHigherMTC m 1 κ = 1 ∧ digitalHigherMTC m 2 κ = 0 ∧
      ¬ digitalHigherMTC m 1 κ ≤ digitalHigherMTC m 2 κ := by
  have h1 : digitalHigherMTC m 1 κ = 1 := digitalHigherMTC_one m κ
  have hfst : DigitalNullhomotopic (κ ⊠ κ) κ Prod.fst :=
    hc.digitalNullhomotopic_of_codomain (digitalContinuous_fst κ κ)
  have hsnd : DigitalNullhomotopic (κ ⊠ κ) κ Prod.snd :=
    hc.digitalNullhomotopic_of_codomain (digitalContinuous_snd κ κ)
  have hhom : DigitalHomotopic (κ ⊠ κ) κ Prod.fst Prod.snd :=
    hfst.digitalHomotopic_of_preconnected hc.preconnected hsnd
  have h2 : digitalHigherMTC m 2 κ = 0 := by
    rw [digitalHigherMTC_two]
    exact digitalMDist_eq_zero_of_digitalHomotopic hhom m
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  decide

/-- Concrete counterexample on the two-point digital interval `[0, 1]_ℤ`
(`digitalIntervalGraph 0 1`) showing `digitalHigherMTC m 1 (digitalIntervalGraph 0 1) = 1 > 0 =
digitalHigherMTC m 2 (digitalIntervalGraph 0 1)`. -/
theorem not_digitalHigherMTC_one_le_two_digitalIntervalGraph (m : ℕ) :
    digitalHigherMTC m 1 (digitalIntervalGraph 0 1) = 1 ∧
      digitalHigherMTC m 2 (digitalIntervalGraph 0 1) = 0 ∧
      ¬ digitalHigherMTC m 1 (digitalIntervalGraph 0 1) ≤
        digitalHigherMTC m 2 (digitalIntervalGraph 0 1) :=
  not_digitalHigherMTC_one_le_two_of_digitalContractible m
    (digitalContractible_digitalIntervalGraph (by norm_num : (0 : ℤ) ≤ 1))

/-- Higher digital $m$-homotopic distance is bounded above by the higher digital
$m$-topological complexity of the codomain (Proposition 4.7): for `1 ≤ n` and digitally
continuous maps `h : Fin n → A → B`, `digitalHigherMDist m κ μ h ≤ digitalHigherMTC m n μ`. -/
theorem digitalHigherMDist_le_digitalHigherMTC (m : ℕ) {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} {n : ℕ} (hn : 1 ≤ n) {h : Fin n → A → B}
    (hh : ∀ i, DigitalContinuous κ μ (h i)) :
    digitalHigherMDist m κ μ h ≤ digitalHigherMTC m n μ := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hgt
  · have hz : digitalHigherMDist m κ μ h = 0 :=
      (digitalHigherMDist_eq_zero_iff m κ μ h).mpr fun i₁ i₂ ↦ by
        rw [Subsingleton.elim i₁ i₂]
        exact DigitalMHomotopic.refl (hh i₂)
    rw [hz, digitalHigherMTC_one]
    exact bot_le
  · have hne : n ≠ 1 := by omega
    rw [digitalHigherMTC_of_ne_one μ hne]
    let φ : A → (Fin n → B) := fun a i ↦ h i a
    have hφ : DigitalContinuous κ (strongPi fun _ : Fin n ↦ μ) φ := digitalContinuous_piMk hh
    have hcomp : h = fun i ↦ (fun y : Fin n → B ↦ y i) ∘ φ := rfl
    rw [hcomp]
    exact digitalHigherMDist_comp_right_le m (fun i ↦ digitalContinuous_piEval _ i)
      (fun _ ↦ hφ) (fun _ _ ↦ DigitalHomotopic.refl hφ)

/-- Higher digital $m$-homotopic distance into a preconnected target `(B, μ)` is bounded above
by the digital $m$-category of the domain (Proposition 4.8):
`digitalHigherMDist m κ μ h ≤ digitalMCat m κ`. -/
theorem digitalHigherMDist_le_digitalMCat (m : ℕ) {A B : Type*} (κ : SimpleGraph A)
    {μ : SimpleGraph B} (hconn : μ.Preconnected) {n : ℕ} {h : Fin n → A → B}
    (hh : ∀ i, DigitalContinuous κ μ (h i)) :
    digitalHigherMDist m κ μ h ≤ digitalMCat m κ := by
  refine le_digitalMCat_iff.mpr fun _ ⟨X, huniv, hX⟩ ↦
    digitalHigherMDist_le_coe_iff.mpr ⟨X, huniv, fun j i₁ i₂ P p hp1 hpm φ hφ ↦ ?_⟩
  have hnull := hX j P p hp1 hpm φ hφ
  exact (DigitalNullhomotopic.comp_left (h := (fun x : X j ↦ id x.1) ∘ φ) (hh i₁)
    hnull).digitalHomotopic_of_preconnected hconn
    (DigitalNullhomotopic.comp_left (h := (fun x : X j ↦ id x.1) ∘ φ) (hh i₂) hnull)

/-- Higher sectional motion-planning $m$-section condition on `U ⊆ E × B^{n-1}` for `h : E → B`
and `k = n - 1`: every probe `φ : P → U` out of a finite $m$-dimensional digital complex admits
`z : ℕ` and digitally continuous path families `s : P → Fin k → DigitalContinuousMap [0, z] κ`
starting at
a common point in `E` and ending over `b : Fin k → B` up to digital homotopy. -/
def HasDigitalHigherMapMTCSectionOn (m k : ℕ) {E B : Type*} (κ : SimpleGraph E) (μ : SimpleGraph B)
    (h : E → B) (U : Set (E × (Fin k → B))) : Prop :=
  ∀ (P : Finset (Fin m → ℤ)) (p : ℕ), 1 ≤ p → p ≤ m →
    ∀ φ : ↥(P : Set (Fin m → ℤ)) → U,
      DigitalContinuous ((digitalGridGraph m p).induce (P : Set (Fin m → ℤ)))
        ((κ ⊠ strongPi fun _ : Fin k ↦ μ).induce U) φ →
      ∃ (z : ℕ) (s : ↥(P : Set (Fin m → ℤ)) →
          Fin k → DigitalContinuousMap (digitalIntervalGraph 0 (z : ℤ)) κ),
        (∀ r : Fin k, DigitalContinuous ((digitalGridGraph m p).induce (P : Set (Fin m → ℤ)))
          (digitalFnGraph (digitalIntervalGraph 0 (z : ℤ)) κ) (fun x ↦ s x r)) ∧
        (∀ (x : ↥(P : Set (Fin m → ℤ))) (r₁ r₂ : Fin k),
          (s x r₁) (digitalIntervalZero z) = (s x r₂) (digitalIntervalZero z)) ∧
        DigitalHomotopic ((digitalGridGraph m p).induce (P : Set (Fin m → ℤ)))
          (κ ⊠ strongPi fun _ : Fin k ↦ μ)
          (fun x ↦ (if hk : 0 < k then (s x ⟨0, hk⟩) (digitalIntervalZero z) else (φ x).1.1,
            fun r ↦ h ((s x r) (digitalIntervalEnd z))))
          (fun x ↦ (φ x).1)

/-- Existence of a `(q + 1)`-subset cover of `E × (Fin k → B)` each piece of which satisfies
`HasDigitalHigherMapMTCSectionOn m k κ μ h`. -/
def HasDigitalHigherMapMTCCover (m k : ℕ) {E B : Type*} (κ : SimpleGraph E) (μ : SimpleGraph B)
    (h : E → B) (q : ℕ) : Prop :=
  ∃ X : Fin (q + 1) → Set (E × (Fin k → B)), (⋃ j, X j) = Set.univ ∧
    ∀ j : Fin (q + 1), HasDigitalHigherMapMTCSectionOn m k κ μ h (X j)

/-- Higher sectional digital map $m$-topological complexity $n\text{-}\mathrm{TC}^m(h; \kappa, \mu)$
in `ℕ∞`: `1` when `n = 1`, and the infimum of `(q : ℕ∞)` over `(q + 1)`-covers of
`E × (Fin (n - 1) → B)` admitting local motion-planning path sections when `n ≠ 1`. -/
noncomputable def digitalHigherMapMTC (m n : ℕ) {E B : Type*} (κ : SimpleGraph E)
    (μ : SimpleGraph B) (h : E → B) : ℕ∞ :=
  if n = 1 then 1 else
    sInf ((fun q : ℕ ↦ (q : ℕ∞)) '' { q : ℕ | HasDigitalHigherMapMTCCover m (n - 1) κ μ h q })

theorem digitalHigherMapMTC_def (m n : ℕ) {E B : Type*} (κ : SimpleGraph E) (μ : SimpleGraph B)
    (h : E → B) : digitalHigherMapMTC m n κ μ h =
      if n = 1 then 1 else
        sInf ((fun q : ℕ ↦ (q : ℕ∞)) ''
          { q : ℕ | HasDigitalHigherMapMTCCover m (n - 1) κ μ h q }) :=
  rfl

@[simp] theorem digitalHigherMapMTC_one (m : ℕ) {E B : Type*} (κ : SimpleGraph E)
    (μ : SimpleGraph B) (h : E → B) : digitalHigherMapMTC m 1 κ μ h = 1 := rfl

private lemma hasDigitalHigherMapMTCCover_mono {m k : ℕ} {E B : Type*} {κ : SimpleGraph E}
    {μ : SimpleGraph B} {h : E → B} {q₁ q₂ : ℕ} (hq : q₁ ≤ q₂)
    (H : HasDigitalHigherMapMTCCover m k κ μ h q₁) :
    HasDigitalHigherMapMTCCover m k κ μ h q₂ := by
  rcases H with ⟨X, huniv, hX⟩
  refine ⟨fun j ↦ if hj : j.1 < q₁ + 1 then X ⟨j.1, hj⟩ else X 0,
    Set.eq_univ_iff_forall.mpr fun a ↦ ?_, fun j ↦ ?_⟩
  · obtain ⟨j, haj⟩ := Set.mem_iUnion.mp (huniv.symm ▸ Set.mem_univ a)
    exact Set.mem_iUnion.mpr ⟨⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_succ hq)⟩,
      by simp [j.2, haj]⟩
  · by_cases hj : j.1 < q₁ + 1
    · simp only [hj, ↓reduceDIte]; exact hX ⟨j.1, hj⟩
    · simp only [hj, ↓reduceDIte]; exact hX 0

private theorem digitalHigherMapMTC_eq_digitalHigherMDist_aux {E B : Type*}
    {κ : SimpleGraph E} {μ : SimpleGraph B} {h : E → B} (hf : IsDigitalFibration κ μ h)
    (m : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    sInf ((fun q : ℕ ↦ (q : ℕ∞)) '' { q : ℕ | HasDigitalHigherMapMTCCover m (n - 1) κ μ h q }) =
      digitalHigherMDist m (κ ⊠ strongPi fun _ : Fin (n - 1) ↦ μ) μ
        (fun i : Fin n ↦
          (@Fin.cons (n - 1) (fun _ ↦ E × (Fin (n - 1) → B) → B) (h ∘ Prod.fst)
            (fun (r : Fin (n - 1)) (p : E × (Fin (n - 1) → B)) ↦ p.2 r))
            (i.cast (by omega))) := by
  have hkpos : 0 < n - 1 := by omega
  let κE := κ ⊠ strongPi fun _ : Fin (n - 1) ↦ μ
  let F : Fin n → E × (Fin (n - 1) → B) → B := fun i ↦
    (@Fin.cons (n - 1) (fun _ ↦ E × (Fin (n - 1) → B) → B) (h ∘ Prod.fst)
      (fun (r : Fin (n - 1)) (p : E × (Fin (n - 1) → B)) ↦ p.2 r))
      (i.cast (by omega))
  have hF0 : F ⟨0, by omega⟩ = h ∘ Prod.fst := rfl
  have hFsucc : ∀ r : Fin (n - 1), F ⟨r.1 + 1, by omega⟩ = fun p ↦ p.2 r := fun _ ↦ rfl
  have hFcont : ∀ i : Fin n, DigitalContinuous κE μ (F i) := by
    intro i
    rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi_eq, hF0]
      exact hf.digitalContinuous.comp (digitalContinuous_fst κ _)
    · let r : Fin (n - 1) := ⟨i.1 - 1, by omega⟩
      have hi_eq : i = ⟨r.1 + 1, by omega⟩ := Fin.ext (by simp [r]; omega)
      rw [hi_eq, hFsucc r]
      exact (digitalContinuous_piEval _ r).comp (digitalContinuous_snd κ _)
  have hle_iff : ∀ q : ℕ,
      sInf ((fun r : ℕ ↦ (r : ℕ∞)) ''
        { r : ℕ | HasDigitalHigherMapMTCCover m (n - 1) κ μ h r }) ≤
        (q : ℕ∞) ↔ HasDigitalHigherMapMTCCover m (n - 1) κ μ h q := by
    intro q
    refine ⟨fun hle ↦ ?_, fun hq ↦ sInf_le ⟨q, hq, rfl⟩⟩
    by_contra hnot
    have hlb : ((q + 1 : ℕ) : ℕ∞) ≤
        sInf ((fun r : ℕ ↦ (r : ℕ∞)) ''
          { r : ℕ | HasDigitalHigherMapMTCCover m (n - 1) κ μ h r }) := by
      refine le_sInf ?_
      rintro _ ⟨r, hr, rfl⟩
      have hgt : q + 1 ≤ r := by
        by_contra! hlt
        exact hnot (hasDigitalHigherMapMTCCover_mono (Nat.le_of_lt_succ hlt) hr)
      exact Nat.cast_le.mpr hgt
    have hbad : q + 1 ≤ q := Nat.cast_le.mp (hlb.trans hle)
    omega
  refine le_antisymm ?_ ?_
  · refine le_digitalHigherMDist_iff.mpr fun q ⟨X, huniv, hX⟩ ↦
      (hle_iff q).mpr ⟨X, huniv, fun j P p hp1 hpm φ hφ ↦ ?_⟩
    let δP := (digitalGridGraph m p).induce (P : Set (Fin m → ℤ))
    have hlift : ∀ r : Fin (n - 1), ∃ (z_r : ℕ)
        (K_r : ↥(P : Set (Fin m → ℤ)) × Set.Icc (0 : ℤ) (z_r : ℤ) → E),
        DigitalContinuous (δP ⊠ digitalIntervalGraph 0 (z_r : ℤ)) κ K_r ∧
        (∀ x, K_r (x, digitalIntervalZero z_r) = (φ x).1.1) ∧
        (∀ x, h (K_r (x, digitalIntervalEnd z_r)) = (φ x).1.2 r) := by
      intro r
      obtain ⟨z_r, K, hK, h0, hz⟩ := hX j ⟨0, by omega⟩ ⟨r.1 + 1, by omega⟩ P p hp1 hpm φ hφ
      obtain ⟨K', hK', hproj, hinit⟩ := hf.hasDigitalHLP δP z_r (fun x ↦ (φ x).1.1) K
        (((digitalContinuous_fst κ _).restrict (X j)).comp hφ) hK (fun x ↦ (h0 x).symm)
      exact ⟨z_r, K', hK', hinit, fun x ↦ (hproj (x, digitalIntervalEnd z_r)).trans (hz x)⟩
    choose zr Kr hKr hKr0 hKrz using hlift
    let z : ℕ := Finset.univ.sup zr
    have hzr_le : ∀ r : Fin (n - 1), zr r ≤ z := fun r ↦ Finset.le_sup (Finset.mem_univ r)
    let Kpad : ∀ r : Fin (n - 1),
        DigitalContinuousMap (δP ⊠ digitalIntervalGraph 0 (z : ℤ)) κ := fun r ↦
      ⟨fun u ↦ Kr r (u.1, ⟨min u.2.1 (zr r : ℤ),
        ⟨le_min u.2.2.1 (Nat.cast_nonneg _), min_le_right _ _⟩⟩),
        (hKr r).comp ((digitalContinuous_fst δP _).prodMk
          (digitalContinuous_iff_adjOrEq.mpr fun u v huv ↦ by
            have ht := digitalIntervalGraph_adjOrEq_iff_natAbs.mp
              (strongProd_adjOrEq_iff.mp (Or.inl huv)).2
            rw [digitalIntervalGraph_adjOrEq_iff_natAbs]
            change (min u.2.1 (zr r : ℤ) - min v.2.1 (zr r : ℤ)).natAbs ≤ 1
            simp only [min_def]; split_ifs <;> omega))⟩
    let KpadC := fun r ↦ DigitalContinuousMap.curry (Kpad r)
    have h0eq : ∀ (r : Fin (n - 1)) (x : ↥(P : Set (Fin m → ℤ))),
        (KpadC r x) (digitalIntervalZero z) = Kr r (x, digitalIntervalZero (zr r)) :=
      fun r x ↦ congrArg (fun t ↦ Kr r (x, t)) (Subtype.ext (min_eq_left (Nat.cast_nonneg _)))
    have heifeq : ∀ (r : Fin (n - 1)) (x : ↥(P : Set (Fin m → ℤ))),
        (KpadC r x) (digitalIntervalEnd z) = Kr r (x, digitalIntervalEnd (zr r)) :=
      fun r x ↦ congrArg (fun t ↦ Kr r (x, t))
        (Subtype.ext (min_eq_right (Nat.cast_le.mpr (hzr_le r))))
    refine ⟨z, fun x r ↦ KpadC r x, fun r ↦ (KpadC r).digitalContinuous,
      fun x r₁ r₂ ↦ ?_, ?_⟩
    · rw [h0eq r₁ x, h0eq r₂ x]
      exact (hKr0 r₁ x).trans (hKr0 r₂ x).symm
    · have heq : (fun x ↦ (if hk : 0 < n - 1 then
          (KpadC ⟨0, hk⟩ x) (digitalIntervalZero z) else (φ x).1.1,
          fun r ↦ h ((KpadC r x) (digitalIntervalEnd z)))) = fun x ↦ (φ x).1 := by
        ext x r
        · simp only [hkpos, ↓reduceDIte]
          rw [h0eq ⟨0, hkpos⟩ x]
          exact hKr0 ⟨0, hkpos⟩ x
        · dsimp only
          rw [heifeq r x]
          exact hKrz r x
      have h_lhs_cont : DigitalContinuous δP (κ ⊠ strongPi fun _ : Fin (n - 1) ↦ μ)
          (fun x ↦ (if hk : 0 < n - 1 then
            (KpadC ⟨0, hk⟩ x) (digitalIntervalZero z) else (φ x).1.1,
            fun r ↦ h ((KpadC r x) (digitalIntervalEnd z)))) := by
        refine DigitalContinuous.prodMk ?_ (digitalContinuous_piMk fun r ↦ ?_)
        · simp only [hkpos, ↓reduceDIte]
          exact fun u v huv ↦ (Kpad ⟨0, hkpos⟩).digitalContinuous
            ⟨fun heq' ↦ huv.ne (Prod.mk.inj heq').1, Or.inr huv, Or.inl rfl⟩
        · exact hf.digitalContinuous.comp fun u v huv ↦ (Kpad r).digitalContinuous
            ⟨fun heq' ↦ huv.ne (Prod.mk.inj heq').1, Or.inr huv, Or.inl rfl⟩
      exact DigitalHomotopic.of_eq h_lhs_cont heq
  · refine le_sInf ?_
    rintro _ ⟨q, ⟨X, huniv, hX⟩, rfl⟩
    rw [digitalHigherMDist_le_coe_iff, hasDigitalHigherMDistCover_iff_chain hFcont]
    refine ⟨X, huniv, fun j i hi P p hp1 hpm φ hφ ↦ ?_⟩
    obtain ⟨z, s, hs, hsame0, hsec⟩ := hX j P p hp1 hpm φ hφ
    have h0_hom : DigitalHomotopic ((digitalGridGraph m p).induce (P : Set (Fin m → ℤ))) μ
        (fun x ↦ F ⟨0, by omega⟩ (φ x).1)
        (fun x ↦ h ((s x ⟨0, hkpos⟩) (digitalIntervalZero z))) := by
      have hfst := (hsec.comp_left (digitalContinuous_fst κ _)).symm.comp_left hf.digitalContinuous
      simpa [hF0, hkpos] using hfst
    have hsucc_hom : ∀ r : Fin (n - 1),
        DigitalHomotopic ((digitalGridGraph m p).induce (P : Set (Fin m → ℤ))) μ
          (fun x ↦ F ⟨r.1 + 1, by omega⟩ (φ x).1)
          (fun x ↦ h ((s x ⟨0, hkpos⟩) (digitalIntervalZero z))) := by
      intro r
      have hr1 : DigitalHomotopic ((digitalGridGraph m p).induce (P : Set (Fin m → ℤ))) μ
          (fun x ↦ F ⟨r.1 + 1, by omega⟩ (φ x).1)
          (fun x ↦ h ((s x r) (digitalIntervalEnd z))) := by
        have hsnd := ((hsec.comp_left (digitalContinuous_snd κ _)).symm).comp_left
          (digitalContinuous_piEval (fun _ : Fin (n - 1) ↦ μ) r)
        simpa [hFsucc] using hsnd
      have hr2 : DigitalHomotopic ((digitalGridGraph m p).induce (P : Set (Fin m → ℤ))) μ
          (fun x ↦ h ((s x r) (digitalIntervalEnd z)))
          (fun x ↦ h ((s x r) (digitalIntervalZero z))) :=
        ((digitalHomotopic_endpoints_of_pathMap (hs r)).symm).comp_left hf.digitalContinuous
      have hr3 : (fun x ↦ h ((s x r) (digitalIntervalZero z))) =
          fun x ↦ h ((s x ⟨0, hkpos⟩) (digitalIntervalZero z)) :=
        funext fun x ↦ congrArg h (hsame0 x r ⟨0, hkpos⟩)
      exact hr1.trans (hr3 ▸ hr2)
    rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
    · have hnext_eq : (⟨i.1 + 1, hi⟩ : Fin n) = ⟨(⟨0, hkpos⟩ : Fin (n - 1)).1 + 1, by omega⟩ :=
        Fin.ext (by simp [hi0])
      have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hnext_eq, hi_eq]
      exact h0_hom.trans (hsucc_hom ⟨0, hkpos⟩).symm
    · let r : Fin (n - 1) := ⟨i.1 - 1, by omega⟩
      let rNext : Fin (n - 1) := ⟨i.1, by omega⟩
      have hnext_eq : (⟨i.1 + 1, hi⟩ : Fin n) = ⟨rNext.1 + 1, by omega⟩ := Fin.ext rfl
      have hi_eq : i = ⟨r.1 + 1, by omega⟩ := Fin.ext (by simp [r]; omega)
      rw [hnext_eq, hi_eq]
      exact (hsucc_hom r).trans (hsucc_hom rNext).symm

/-- For every digital fibration `IsDigitalFibration κ μ h` and `2 ≤ n`, the higher sectional
map $m$-topological complexity `digitalHigherMapMTC m n κ μ h` equals the higher digital
$m$-homotopic distance of `(h ∘ pr_0, pr_1, …, pr_{n-1})` on `E × (Fin (n - 1) → B)`
(Corollary 4.9). -/
theorem digitalHigherMapMTC_eq_digitalHigherMDist_of_isDigitalFibration {E B : Type*}
    {κ : SimpleGraph E} {μ : SimpleGraph B} {h : E → B} (hf : IsDigitalFibration κ μ h)
    (m : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    digitalHigherMapMTC m n κ μ h =
      digitalHigherMDist m (κ ⊠ strongPi fun _ : Fin (n - 1) ↦ μ) μ
        (fun i : Fin n ↦
          (@Fin.cons (n - 1) (fun _ ↦ E × (Fin (n - 1) → B) → B) (h ∘ Prod.fst)
            (fun (r : Fin (n - 1)) (p : E × (Fin (n - 1) → B)) ↦ p.2 r))
            (i.cast (by omega))) := by
  have hne : n ≠ 1 := by omega
  simp only [digitalHigherMapMTC_def, hne, ↓reduceIte]
  exact digitalHigherMapMTC_eq_digitalHigherMDist_aux hf m hn

/-- Higher domain-product map $m$-complexity never exceeds its classical counterpart
(Corollary 4.10): `digitalDomHigherMapMTC m n κ μ h ≤ digitalDomHigherMapTC n κ μ h`. -/
theorem digitalDomHigherMapMTC_le_digitalDomHigherMapTC (m n : ℕ) {E B : Type*}
    (κ : SimpleGraph E) (μ : SimpleGraph B) (h : E → B) :
    digitalDomHigherMapMTC m n κ μ h ≤ digitalDomHigherMapTC n κ μ h :=
  digitalHigherMDist_le_digitalHigherDist m (strongPi fun _ : Fin n ↦ κ) μ (fun i x ↦ h (x i))

/-- Higher digital $m$-topological complexity never exceeds classical higher digital topological
complexity (Corollary 4.10): `digitalHigherMTC m n κ ≤ digitalHigherTC n κ`. -/
theorem digitalHigherMTC_le_digitalHigherTC (m n : ℕ) {A : Type*} (κ : SimpleGraph A) :
    digitalHigherMTC m n κ ≤ digitalHigherTC n κ := by
  rcases eq_or_ne n 1 with rfl | hne
  · rw [digitalHigherMTC_one, digitalHigherTC_one]
  · rw [digitalHigherMTC_of_ne_one κ hne, digitalHigherTC_of_ne_one hne κ]
    exact digitalHigherMDist_le_digitalHigherDist m (strongPi fun _ : Fin n ↦ κ) κ (fun i x ↦ x i)

private lemma digitalHigherMDist_le_of_digitalMHomotopyEquiv {m n : ℕ} {A₁ A₂ B₁ B₂ : Type*}
    {κ₁ : SimpleGraph A₁} {κ₂ : SimpleGraph A₂} {μ₁ : SimpleGraph B₁} {μ₂ : SimpleGraph B₂}
    (e₁ : DigitalMHomotopyEquiv m μ₁ μ₂) (e₂ : DigitalMHomotopyEquiv m κ₂ κ₁)
    {f : Fin n → A₁ → B₁} (hf : ∀ i, DigitalContinuous κ₁ μ₁ (f i))
    {g : Fin n → A₂ → B₂}
    (hcomm : ∀ i, DigitalMHomotopic m κ₂ μ₂ (e₁.toFun ∘ f i ∘ e₂.toFun) (g i)) :
    digitalHigherMDist m κ₂ μ₂ g ≤ digitalHigherMDist m κ₁ μ₁ f := by
  rw [← digitalHigherMDist_congr_of_digitalMHomotopic m hcomm]
  calc digitalHigherMDist m κ₂ μ₂ (fun i ↦ e₁.toFun ∘ f i ∘ e₂.toFun)
      ≤ digitalHigherMDist m κ₁ μ₂ (fun i ↦ e₁.toFun ∘ f i) :=
        digitalHigherMDist_comp_right_le_of_digitalMHomotopic m
          (fun i ↦ e₁.digitalContinuous_toFun.comp (hf i))
          (fun _ ↦ e₂.digitalContinuous_toFun)
          (fun _ _ ↦ DigitalMHomotopic.refl e₂.digitalContinuous_toFun)
    _ ≤ digitalHigherMDist m κ₁ μ₁ f :=
        digitalHigherMDist_comp_left_le_of_digitalMHomotopic m
          (fun _ ↦ e₁.digitalContinuous_toFun)
          (fun _ _ ↦ DigitalMHomotopic.refl e₁.digitalContinuous_toFun)

/-- Homotopy-commutative square invariance of `digitalHigherMDist` under digital $m$-homotopy
equivalences (Theorem 4.11): if `ω₁ : DigitalMHomotopyEquiv m μ₁ μ₂` and
`ω₂ : DigitalMHomotopyEquiv m κ₂ κ₁` satisfy `ω₁.toFun ∘ h i ∘ ω₂.toFun ≃_m k i` for all `i`,
then `digitalHigherMDist m κ₁ μ₁ h = digitalHigherMDist m κ₂ μ₂ k`. -/
theorem digitalHigherMDist_eq_of_digitalMHomotopyEquiv {m n : ℕ} {A₁ A₂ B₁ B₂ : Type*}
    {κ₁ : SimpleGraph A₁} {κ₂ : SimpleGraph A₂} {μ₁ : SimpleGraph B₁} {μ₂ : SimpleGraph B₂}
    (ω₁ : DigitalMHomotopyEquiv m μ₁ μ₂) (ω₂ : DigitalMHomotopyEquiv m κ₂ κ₁)
    {h : Fin n → A₁ → B₁} (hh : ∀ i, DigitalContinuous κ₁ μ₁ (h i))
    {k : Fin n → A₂ → B₂} (hk : ∀ i, DigitalContinuous κ₂ μ₂ (k i))
    (hsq : ∀ i, DigitalMHomotopic m κ₂ μ₂ (ω₁.toFun ∘ h i ∘ ω₂.toFun) (k i)) :
    digitalHigherMDist m κ₁ μ₁ h = digitalHigherMDist m κ₂ μ₂ k := by
  refine le_antisymm ?_ (digitalHigherMDist_le_of_digitalMHomotopyEquiv ω₁ ω₂ hh hsq)
  refine digitalHigherMDist_le_of_digitalMHomotopyEquiv ω₁.symm ω₂.symm hk fun i ↦ ?_
  have h1 : DigitalMHomotopic m κ₁ μ₁
      (ω₁.invFun ∘ (ω₁.toFun ∘ h i ∘ ω₂.toFun) ∘ ω₂.invFun)
      (ω₁.invFun ∘ k i ∘ ω₂.invFun) :=
    ((hsq i).comp_right ω₂.digitalContinuous_invFun).comp_left ω₁.digitalContinuous_invFun
  have h2 : DigitalMHomotopic m κ₁ μ₁
      (ω₁.invFun ∘ (ω₁.toFun ∘ h i ∘ ω₂.toFun) ∘ ω₂.invFun)
      ((ω₁.invFun ∘ ω₁.toFun) ∘ h i ∘ (ω₂.toFun ∘ ω₂.invFun)) :=
    DigitalMHomotopic.refl
      (ω₁.digitalContinuous_invFun.comp
        (ω₁.digitalContinuous_toFun.comp
          ((hh i).comp (ω₂.digitalContinuous_toFun.comp ω₂.digitalContinuous_invFun))))
  have h3 : DigitalMHomotopic m κ₁ μ₁
      ((ω₁.invFun ∘ ω₁.toFun) ∘ h i ∘ (ω₂.toFun ∘ ω₂.invFun))
      (h i ∘ (ω₂.toFun ∘ ω₂.invFun)) :=
    ω₁.left_inv.comp_right
      ((hh i).comp (ω₂.digitalContinuous_toFun.comp ω₂.digitalContinuous_invFun))
  have h4 : DigitalMHomotopic m κ₁ μ₁ (h i ∘ (ω₂.toFun ∘ ω₂.invFun)) (h i) :=
    ω₂.right_inv.comp_left (hh i)
  exact h1.symm.trans (h2.trans (h3.trans h4))

/-- Homotopy-commutative square invariance of `digitalHigherMDist` under digital homotopy
equivalences (Theorem 4.11). -/
theorem digitalHigherMDist_eq_of_digitalHomotopyEquiv {m n : ℕ} {A₁ A₂ B₁ B₂ : Type*}
    {κ₁ : SimpleGraph A₁} {κ₂ : SimpleGraph A₂} {μ₁ : SimpleGraph B₁} {μ₂ : SimpleGraph B₂}
    (ω₁ : DigitalHomotopyEquiv μ₁ μ₂) (ω₂ : DigitalHomotopyEquiv κ₂ κ₁)
    {h : Fin n → A₁ → B₁} (hh : ∀ i, DigitalContinuous κ₁ μ₁ (h i))
    {k : Fin n → A₂ → B₂} (hk : ∀ i, DigitalContinuous κ₂ μ₂ (k i))
    (hsq : ∀ i, DigitalHomotopic κ₂ μ₂ (ω₁.toFun ∘ h i ∘ ω₂.toFun) (k i)) :
    digitalHigherMDist m κ₁ μ₁ h = digitalHigherMDist m κ₂ μ₂ k :=
  digitalHigherMDist_eq_of_digitalMHomotopyEquiv
    (toDigitalMHomotopyEquiv ω₁) (toDigitalMHomotopyEquiv ω₂) hh hk
    fun i ↦ digitalMHomotopic_of_digitalHomotopic (hsq i)

private lemma digitalMapMCat_le_of_digitalMHomotopyEquiv {m : ℕ} {A₁ A₂ B₁ B₂ : Type*}
    {κ₁ : SimpleGraph A₁} {κ₂ : SimpleGraph A₂} {μ₁ : SimpleGraph B₁} {μ₂ : SimpleGraph B₂}
    (e₁ : DigitalMHomotopyEquiv m μ₁ μ₂) (e₂ : DigitalMHomotopyEquiv m κ₂ κ₁)
    {f : A₁ → B₁} {g : A₂ → B₂}
    (hcomm : DigitalMHomotopic m κ₂ μ₂ (e₁.toFun ∘ f ∘ e₂.toFun) g) :
    digitalMapMCat m κ₂ μ₂ g ≤ digitalMapMCat m κ₁ μ₁ f := by
  refine le_digitalMapMCat_iff.mpr fun _ ⟨X, huniv, hX⟩ ↦
    digitalMapMCat_le_coe_iff.mpr ⟨fun j ↦ e₂.toFun ⁻¹' X j, ?_, fun j P p hp1 hpm φ hφ ↦ ?_⟩
  · rw [← Set.preimage_iUnion, huniv, Set.preimage_univ]
  · let φ' : ↥(P : Set (Fin m → ℤ)) → X j := fun u ↦ ⟨e₂.toFun (φ u).1, (φ u).2⟩
    have hφ' : DigitalContinuous ((digitalGridGraph m p).induce (P : Set (Fin m → ℤ)))
        (κ₁.induce (X j)) φ' :=
      (e₂.digitalContinuous_toFun.comp ((digitalContinuous_subtypeVal κ₂ _).comp hφ)).subtypeMk
        fun u ↦ (φ u).2
    obtain ⟨y₁, hy₁⟩ := hX j P p hp1 hpm φ' hφ'
    have h1 : DigitalHomotopic ((digitalGridGraph m p).induce (P : Set (Fin m → ℤ))) μ₂
        (g ∘ (fun u ↦ (φ u).1)) ((e₁.toFun ∘ f ∘ e₂.toFun) ∘ (fun u ↦ (φ u).1)) :=
      (hcomm.comp_right ((digitalContinuous_subtypeVal κ₂ _).comp hφ)).symm
        P p hp1 hpm id (digitalContinuous_id _)
    have h2 : DigitalHomotopic ((digitalGridGraph m p).induce (P : Set (Fin m → ℤ))) μ₂
        ((e₁.toFun ∘ f ∘ e₂.toFun) ∘ (fun u ↦ (φ u).1))
        (Function.const _ (e₁.toFun y₁)) :=
      DigitalHomotopic.comp_left e₁.digitalContinuous_toFun hy₁
    exact ⟨e₁.toFun y₁, h1.trans h2⟩

/-- Digital $m$-homotopy invariance of `digitalMapMCat` under an $m$-homotopy-commutative
square with digital $m$-homotopy equivalences (Corollary 4.12). -/
theorem DigitalMHomotopyEquiv.digitalMapMCat_eq {m : ℕ} {A₁ A₂ B₁ B₂ : Type*}
    {κ₁ : SimpleGraph A₁} {κ₂ : SimpleGraph A₂} {μ₁ : SimpleGraph B₁} {μ₂ : SimpleGraph B₂}
    (ω₁ : DigitalMHomotopyEquiv m μ₁ μ₂) (ω₂ : DigitalMHomotopyEquiv m κ₂ κ₁)
    {h : A₁ → B₁} (hh : DigitalContinuous κ₁ μ₁ h) {k : A₂ → B₂}
    (hsq : DigitalMHomotopic m κ₂ μ₂ (ω₁.toFun ∘ h ∘ ω₂.toFun) k) :
    digitalMapMCat m κ₁ μ₁ h = digitalMapMCat m κ₂ μ₂ k := by
  refine le_antisymm ?_ (digitalMapMCat_le_of_digitalMHomotopyEquiv ω₁ ω₂ hsq)
  refine digitalMapMCat_le_of_digitalMHomotopyEquiv ω₁.symm ω₂.symm ?_
  have h1 : DigitalMHomotopic m κ₁ μ₁
      (ω₁.invFun ∘ (ω₁.toFun ∘ h ∘ ω₂.toFun) ∘ ω₂.invFun)
      (ω₁.invFun ∘ k ∘ ω₂.invFun) :=
    (hsq.comp_right ω₂.digitalContinuous_invFun).comp_left ω₁.digitalContinuous_invFun
  have h2 : DigitalMHomotopic m κ₁ μ₁
      ((ω₁.invFun ∘ ω₁.toFun) ∘ h ∘ (ω₂.toFun ∘ ω₂.invFun))
      (h ∘ (ω₂.toFun ∘ ω₂.invFun)) :=
    ω₁.left_inv.comp_right (hh.comp (ω₂.digitalContinuous_toFun.comp ω₂.digitalContinuous_invFun))
  have h3 : DigitalMHomotopic m κ₁ μ₁ (h ∘ (ω₂.toFun ∘ ω₂.invFun)) h :=
    ω₂.right_inv.comp_left hh
  exact h1.symm.trans (h2.trans h3)

/-- Digital homotopy invariance of `digitalMapMCat` under a homotopy-commutative square with
digital homotopy equivalences (Corollary 4.12). -/
theorem DigitalHomotopyEquiv.digitalMapMCat_eq {m : ℕ} {A₁ A₂ B₁ B₂ : Type*}
    {κ₁ : SimpleGraph A₁} {κ₂ : SimpleGraph A₂} {μ₁ : SimpleGraph B₁} {μ₂ : SimpleGraph B₂}
    (ω₁ : DigitalHomotopyEquiv μ₁ μ₂) (ω₂ : DigitalHomotopyEquiv κ₂ κ₁)
    {h : A₁ → B₁} (hh : DigitalContinuous κ₁ μ₁ h) {k : A₂ → B₂}
    (hsq : DigitalHomotopic κ₂ μ₂ (ω₁.toFun ∘ h ∘ ω₂.toFun) k) :
    digitalMapMCat m κ₁ μ₁ h = digitalMapMCat m κ₂ μ₂ k :=
  (toDigitalMHomotopyEquiv ω₁).digitalMapMCat_eq (toDigitalMHomotopyEquiv ω₂) hh
    (digitalMHomotopic_of_digitalHomotopic hsq)

/-- Digital $m$-homotopy invariance of `digitalMCat` (Corollary 4.12). -/
theorem DigitalMHomotopyEquiv.digitalMCat_eq {m : ℕ} {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} (e : DigitalMHomotopyEquiv m κ μ) :
    digitalMCat m κ = digitalMCat m μ :=
  e.digitalMapMCat_eq e.symm (digitalContinuous_id κ) e.right_inv

/-- Digital homotopy invariance of `digitalMCat` (Corollary 4.12). -/
theorem DigitalHomotopyEquiv.digitalMCat_eq {m : ℕ} {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} (e : DigitalHomotopyEquiv κ μ) :
    digitalMCat m κ = digitalMCat m μ :=
  (toDigitalMHomotopyEquiv e).digitalMCat_eq

/-- Digital $m$-homotopy invariance of `digitalHigherMTC` (Corollary 4.12). -/
theorem DigitalMHomotopyEquiv.digitalHigherMTC_eq {m n : ℕ} {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} (e : DigitalMHomotopyEquiv m κ μ) :
    digitalHigherMTC m n κ = digitalHigherMTC m n μ := by
  rcases eq_or_ne n 1 with rfl | hne
  · rw [digitalHigherMTC_one, digitalHigherMTC_one]
  · rw [digitalHigherMTC_of_ne_one κ hne, digitalHigherMTC_of_ne_one μ hne]
    exact digitalHigherMDist_eq_of_digitalMHomotopyEquiv e
      (DigitalMHomotopyEquiv.piCongr fun _ : Fin n ↦ e.symm)
      (fun i ↦ digitalContinuous_piEval _ i) (fun i ↦ digitalContinuous_piEval _ i)
      fun i ↦ e.right_inv.comp_right (digitalContinuous_piEval _ i)

/-- Digital homotopy invariance of `digitalHigherMTC` (Corollary 4.12). -/
theorem DigitalHomotopyEquiv.digitalHigherMTC_eq {m n : ℕ} {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} (e : DigitalHomotopyEquiv κ μ) :
    digitalHigherMTC m n κ = digitalHigherMTC m n μ :=
  (toDigitalMHomotopyEquiv e).digitalHigherMTC_eq

/-- Digital $m$-homotopy invariance of `digitalMTC` (Corollary 4.12). -/
theorem DigitalMHomotopyEquiv.digitalMTC_eq {m : ℕ} {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} (e : DigitalMHomotopyEquiv m κ μ) :
    digitalMTC m κ = digitalMTC m μ := by
  rw [digitalMTC_eq_digitalMDist_fst_snd, digitalMTC_eq_digitalMDist_fst_snd,
    ← digitalHigherMTC_two m κ, ← digitalHigherMTC_two m μ]
  exact e.digitalHigherMTC_eq

/-- Digital homotopy invariance of `digitalMTC` (Corollary 4.12). -/
theorem DigitalHomotopyEquiv.digitalMTC_eq {m : ℕ} {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} (e : DigitalHomotopyEquiv κ μ) :
    digitalMTC m κ = digitalMTC m μ :=
  (toDigitalMHomotopyEquiv e).digitalMTC_eq

/-- Digital homotopy invariance of `digitalDomMapMTC` under a homotopy-commutative square with
digital homotopy equivalences (Corollary 4.12). -/
theorem DigitalHomotopyEquiv.digitalDomMapMTC_eq {m : ℕ} {A₁ A₂ B₁ B₂ : Type*}
    {κ₁ : SimpleGraph A₁} {κ₂ : SimpleGraph A₂} {μ₁ : SimpleGraph B₁} {μ₂ : SimpleGraph B₂}
    (ω₁ : DigitalHomotopyEquiv μ₁ μ₂) (ω₂ : DigitalHomotopyEquiv κ₂ κ₁)
    {h : A₁ → B₁} (hh : DigitalContinuous κ₁ μ₁ h)
    {k : A₂ → B₂} (hk : DigitalContinuous κ₂ μ₂ k)
    (hsq : DigitalHomotopic κ₂ μ₂ (ω₁.toFun ∘ h ∘ ω₂.toFun) k) :
    digitalDomMapMTC m κ₁ μ₁ h = digitalDomMapMTC m κ₂ μ₂ k := by
  rw [← digitalDomHigherMapMTC_two hh, ← digitalDomHigherMapMTC_two hk,
    digitalDomHigherMapMTC_def, digitalDomHigherMapMTC_def]
  exact digitalHigherMDist_eq_of_digitalHomotopyEquiv ω₁
    (DigitalHomotopyEquiv.piCongr fun _ : Fin 2 ↦ ω₂)
    (fun i ↦ hh.comp (digitalContinuous_piEval _ i))
    (fun i ↦ hk.comp (digitalContinuous_piEval _ i))
    fun i ↦ hsq.comp_right (digitalContinuous_piEval _ i)

/-- Digital homotopy invariance of sectional fibration $m$-topological complexity
`digitalMapMTC m κ μ h` under a homotopy-commutative square of digital fibrations
(Corollary 4.12). -/
theorem DigitalHomotopyEquiv.digitalMapMTC_eq_of_isDigitalFibration {m : ℕ}
    {A₁ A₂ B₁ B₂ : Type*} {κ₁ : SimpleGraph A₁} {κ₂ : SimpleGraph A₂}
    {μ₁ : SimpleGraph B₁} {μ₂ : SimpleGraph B₂}
    (ω₁ : DigitalHomotopyEquiv μ₁ μ₂) (ω₂ : DigitalHomotopyEquiv κ₂ κ₁)
    {h : A₁ → B₁} (hf : IsDigitalFibration κ₁ μ₁ h)
    {k : A₂ → B₂} (kf : IsDigitalFibration κ₂ μ₂ k)
    (hsq : DigitalHomotopic κ₂ μ₂ (ω₁.toFun ∘ h ∘ ω₂.toFun) k) :
    digitalMapMTC m κ₁ μ₁ h = digitalMapMTC m κ₂ μ₂ k := by
  rw [digitalMapMTC_eq_digitalMDist_of_isDigitalFibration hf m,
    digitalMapMTC_eq_digitalMDist_of_isDigitalFibration kf m,
    ← digitalHigherMDist_pair (hf.digitalContinuous.comp (digitalContinuous_fst κ₁ μ₁))
      (digitalContinuous_snd κ₁ μ₁),
    ← digitalHigherMDist_pair (kf.digitalContinuous.comp (digitalContinuous_fst κ₂ μ₂))
      (digitalContinuous_snd κ₂ μ₂)]
  let ωProd : DigitalHomotopyEquiv (κ₂ ⊠ μ₂) (κ₁ ⊠ μ₁) :=
    { toFun := Prod.map ω₂.toFun ω₁.invFun
      invFun := Prod.map ω₂.invFun ω₁.toFun
      digitalContinuous_toFun := ω₂.digitalContinuous_toFun.prodMap ω₁.digitalContinuous_invFun
      digitalContinuous_invFun := ω₂.digitalContinuous_invFun.prodMap ω₁.digitalContinuous_toFun
      left_inv := ω₂.left_inv.prodMap ω₁.right_inv
      right_inv := ω₂.right_inv.prodMap ω₁.left_inv }
  refine digitalHigherMDist_eq_of_digitalHomotopyEquiv ω₁ ωProd
    (fun i ↦ by
      fin_cases i
      · exact hf.digitalContinuous.comp (digitalContinuous_fst κ₁ μ₁)
      · exact digitalContinuous_snd κ₁ μ₁)
    (fun i ↦ by
      fin_cases i
      · exact kf.digitalContinuous.comp (digitalContinuous_fst κ₂ μ₂)
      · exact digitalContinuous_snd κ₂ μ₂)
    fun i ↦ ?_
  fin_cases i
  · exact hsq.comp_right (digitalContinuous_fst κ₂ μ₂)
  · exact ω₁.right_inv.comp_right (digitalContinuous_snd κ₂ μ₂)

/-- Digital fiber $m$-homotopy invariance of higher digital $m$-topological complexity
`digitalHigherMTC m n κ` (Proposition 4.13). -/
theorem DigitalFiberMHomotopyEquiv.digitalHigherMTC_eq {m n : ℕ} {A B C : Type*}
    {κ₁ : SimpleGraph A} {κ₂ : SimpleGraph B} {μ : SimpleGraph C}
    {h : A → C} {k : B → C} (e : DigitalFiberMHomotopyEquiv m κ₁ κ₂ μ h k) :
    digitalHigherMTC m n κ₁ = digitalHigherMTC m n κ₂ :=
  e.toDigitalMHomotopyEquiv.digitalHigherMTC_eq

/-- Digital fiber $m$-homotopy invariance of higher domain-product map $m$-complexity
`digitalDomHigherMapMTC m n κ μ h` (Proposition 4.13). -/
theorem DigitalFiberMHomotopyEquiv.digitalDomHigherMapMTC_eq {m n : ℕ} {A B C : Type*}
    {κ₁ : SimpleGraph A} {κ₂ : SimpleGraph B} {μ : SimpleGraph C}
    {h : A → C} {k : B → C} (e : DigitalFiberMHomotopyEquiv m κ₁ κ₂ μ h k) :
    digitalDomHigherMapMTC m n κ₁ μ h = digitalDomHigherMapMTC m n κ₂ μ k := by
  rw [digitalDomHigherMapMTC_def, digitalDomHigherMapMTC_def]
  refine digitalHigherMDist_eq_of_digitalMHomotopyEquiv
    (DigitalMHomotopyEquiv.refl m μ)
    (DigitalMHomotopyEquiv.piCongr fun _ : Fin n ↦ e.symm.toDigitalMHomotopyEquiv)
    (fun i ↦ e.digitalContinuous_left.comp (digitalContinuous_piEval _ i))
    (fun i ↦ e.digitalContinuous_right.comp (digitalContinuous_piEval _ i))
    fun i ↦ ?_
  have heq : (fun y : Fin n → B ↦ h (e.invFun (y i))) = fun y : Fin n → B ↦ k (y i) := by
    ext y
    exact congrFun e.comp_invFun (y i)
  change DigitalMHomotopic m (strongPi fun _ : Fin n ↦ κ₂) μ
    (fun y : Fin n → B ↦ h (e.invFun (y i))) (fun y : Fin n → B ↦ k (y i))
  rw [heq]
  exact DigitalMHomotopic.refl (e.digitalContinuous_right.comp (digitalContinuous_piEval _ i))

end HigherMTCAndInvariance

end Papers.arxiv_2408_15596
