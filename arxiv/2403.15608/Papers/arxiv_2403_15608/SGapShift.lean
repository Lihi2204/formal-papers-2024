module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Elizabeth Sattler,
"Hausdorff and box dimension bounds for subfractals induced by $S$-gap shifts",
arXiv:2403.15608 (v1), https://arxiv.org/abs/2403.15608v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Dynamics.IteratedFunctionSystem.PostCriticallyFinite
public import PaperLib.Dynamics.SymbolicDynamics.Entropy
public import PaperLib.Dynamics.SymbolicDynamics.Sofic
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Symbolic Metric, One-Sided $S$-Gap Shifts, and Climenhaga--Thompson Language Decomposition

This module formalizes the symbolic-dynamical foundations for subfractals induced by one-sided
$S$-gap shifts on the binary alphabet $\{0, 1\}$ (`Bool`, with `false` representing $0$ and `true`
representing $1$) from Elizabeth Sattler, *"Hausdorff and box dimension bounds for subfractals
induced by $S$-gap shifts"*, `arXiv:2403.15608v1`:

1. **Symbolic ultrametric $d_X$ on $\mathbb{N} \to \mathrm{Bool}$**:
   `Papers.arxiv_2403_15608.wordSeqDist` formalizes
   $d_X(\omega, \tau) = (\min\{i \ge 1 : \omega_i \ne \tau_i\})^{-1}$ ($0$ when $\omega = \tau$),
   together with its ultrametric and triangle inequalities, exact prefix-word ball characterization
   `wordSeqDist_lt_inv_iff_prefixWord_eq`, and compatibility `isOpen_iff_wordSeqDist` and
   `nhds_eq_comap_wordSeqDist` with the product topology on $\mathbb{N} \to \mathrm{Bool}$.
2. **One-sided $S$-gap shifts $X_S$**:
   `Papers.arxiv_2403_15608.sGapSeq` constructs $0^n 1 0^{s_0} 1 0^{s_1} 1 \dots$,
   `Papers.arxiv_2403_15608.sGapSeed` forms the shift-invariant dense seed (with $n \le \sup S$
   when $S$ is finite), and `Papers.arxiv_2403_15608.sGapSubshift` defines $X_S$ as its invariant
   closure, with `prefixLanguage_sGapSubshift_eq_seed` identifying finite allowable words of $X_S$
   with prefixes of seed sequences.
3. **Allowable finite words $\mathcal{L}_n(Y)$ and Climenhaga--Thompson decomposition**:
   `Papers.arxiv_2403_15608.subshiftLangFinset` and `Papers.arxiv_2403_15608.sGapLangFinset`
   package $\mathcal{L}_n(Y)$ and $\mathcal{L}_n(X_S)$ with prefix, suffix, submultiplicative, and
   one-step cylinder-splitting APIs. Core blocks `Papers.arxiv_2403_15608.sGapBlock`, uniquely
   factorized core words `Papers.arxiv_2403_15608.sGapCoreWord`, and prefix/core/suffix languages
   (`sGapPrefixLang`, `sGapCoreLang`, `sGapSuffixLang`, `sGapPrefixFinset`, `sGapCoreFinset`,
   `sGapSuffixFinset`) yield $\mathcal{L}(X_S) = \mathcal{C}^p \mathcal{G} \mathcal{C}^s$
   (`prefixLanguage_sGapSubshift_eq_decomp`, `exists_decomp_of_mem_sGapLangFinset`).
4. **Singleton vs nontrivial gap sets, golden-mean shift, and prime-gap shift**:
   bounded complexity `card_sGapLangFinset_singleton_le` for $S = \{s_0\}$, equal-length distinct
   core words `two_le_card_sGapCoreFinset_of_nontrivial` for nontrivial $S$, the exact identity
   `sGapSubshift_posNat_eq_goldenMeanSubshift` for $S = \{s \ge 1\}$, and `primeGapSubshift`.

## Main declarations

* `Papers.arxiv_2403_15608.wordSeqDist`, `Papers.arxiv_2403_15608.wordSeqDist_le_max`,
  `Papers.arxiv_2403_15608.wordSeqDist_lt_inv_iff_prefixWord_eq`,
  `Papers.arxiv_2403_15608.isOpen_iff_wordSeqDist`,
  `Papers.arxiv_2403_15608.nhds_eq_comap_wordSeqDist`: symbolic metric $d_X$ and product-topology
  compatibility.
* `Papers.arxiv_2403_15608.sGapSeq`, `Papers.arxiv_2403_15608.sGapSeed`,
  `Papers.arxiv_2403_15608.sGapSubshift`,
  `Papers.arxiv_2403_15608.prefixLanguage_sGapSubshift_eq_seed`: one-sided $S$-gap shift $X_S$.
* `Papers.arxiv_2403_15608.subshiftLangFinset`, `Papers.arxiv_2403_15608.sGapLangFinset`,
  `Papers.arxiv_2403_15608.sGapBlock`, `Papers.arxiv_2403_15608.sGapCoreWord`,
  `Papers.arxiv_2403_15608.sGapCoreLang`, `Papers.arxiv_2403_15608.sGapCoreFinset`,
  `Papers.arxiv_2403_15608.sGapPrefixLang`, `Papers.arxiv_2403_15608.sGapPrefixFinset`,
  `Papers.arxiv_2403_15608.sGapSuffixLang`, `Papers.arxiv_2403_15608.sGapSuffixFinset`,
  `Papers.arxiv_2403_15608.prefixLanguage_sGapSubshift_eq_decomp`,
  `Papers.arxiv_2403_15608.exists_decomp_of_mem_sGapLangFinset`: finite allowable words and the
  Climenhaga--Thompson decomposition $\mathcal{L}(X_S) = \mathcal{C}^p \mathcal{G} \mathcal{C}^s$.
* `Papers.arxiv_2403_15608.card_sGapLangFinset_singleton_le`,
  `Papers.arxiv_2403_15608.two_le_card_sGapCoreFinset_of_nontrivial`,
  `Papers.arxiv_2403_15608.sGapSubshift_posNat_eq_goldenMeanSubshift`,
  `Papers.arxiv_2403_15608.primeGapSubshift`: singleton vs nontrivial gap sets, golden-mean shift
  identification, and prime-gap shift.

## Source correspondence

* Section 1 (`arXiv:2403.15608v1`, lines 60, 80): $S$-gap shifts on $\{0, 1\}$ and the prime-gap
  shift (`sGapSubshift`, `primeGapSubshift`, `primeSet_nontrivial`).
* Section 2 (`arXiv:2403.15608v1`, lines 86--101): symbolic metric $d_X$ (`wordSeqDist`),
  one-sided $S$-gap shift $X_S$ (`sGapSeq`, `sGapSeed`, `sGapSubshift`), finite allowable words
  $\mathcal{L}_n(Y)$ (`subshiftLangFinset`, `sGapLangFinset`), and language decompositions.
* Section 3 (`arXiv:2403.15608v1`, lines 152--159, 179, 201--216, 307): Climenhaga--Thompson
  prefix, core, and suffix sets $\mathcal{C}^p$, $\mathcal{G}$, $\mathcal{C}^s$, iterated core
  concatenation $(\mathcal{G}_n)^k \subseteq \mathcal{L}_{nk}$, unique block factorization of
  $\mathcal{G}$, and length-$n$ language decomposition.
* Section 4 (`arXiv:2403.15608v1`, lines 427--437): golden-mean shift as the $S$-gap shift for
  $S = \{s \in \mathbb{N} : 1 \le s\}$ (`sGapSubshift_posNat_eq_goldenMeanSubshift`).

## Formalization Notes

None in the definitions and structural language properties covered by this module (following
Climenhaga--Thompson, the empty word belongs to $\mathcal{G}$ and $\mathcal{C}^p$ so that the
index-$0$ terms in the length-$n$ decomposition $i + j + k = n$ are nonempty).
-/

@[expose] public section
noncomputable section
open Filter Function Set SymbolicDynamics.FullShift
open scoped Topology

namespace Papers.arxiv_2403_15608

/-! ### 1. Symbolic sequence compatibility and symbolic metric $d_X$ -/

section SymbolicBridges
variable {A : Type*}
/-- `Dynamics.seqShift` on `ℕ → A` coincides with the unit additive shift `shift 1`. -/
theorem seqShift_eq_shift_one (ω : ℕ → A) : Dynamics.seqShift ω = shift (1 : ℕ) ω := by
  ext n; rw [Dynamics.seqShift_apply, shift_apply, Nat.add_comm]
/-- `Dynamics.seqRestrict` coincides with `SymbolicDynamics.FullShift.prefixWord`. -/
theorem seqRestrict_eq_prefixWord (ω : ℕ → A) (n : ℕ) :
    Dynamics.seqRestrict ω n = prefixWord ω n := by
  induction n generalizing ω with
  | zero => simp
  | succ n ih =>
    rw [Dynamics.seqRestrict_succ, ih (Dynamics.seqShift ω), seqShift_eq_shift_one]
    have hadd := prefixWord_add ω 1 n; rw [Nat.one_add] at hadd
    have h1 : prefixWord ω 1 = [ω 0] := by rw [prefixWord_succ, prefixWord_zero, List.nil_append]
    rw [hadd, h1, List.singleton_append]
/-- `Dynamics.seqAppendWord` coincides with `PiNat.prependWord`. -/
theorem seqAppendWord_eq_prependWord (w : List A) (ω : ℕ → A) :
    Dynamics.seqAppendWord w ω = PiNat.prependWord w ω := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [Dynamics.seqAppendWord_cons, ih]
    change Dynamics.seqPrepend a (PiNat.prependWord w ω) = PiNat.prependWord ([a] ++ w) ω
    rw [PiNat.prependWord_append]; ext n; cases n with
    | zero => rw [Dynamics.seqPrepend_zero, PiNat.prependWord_apply_of_lt (by simp)]; rfl
    | succ n =>
      rw [Dynamics.seqPrepend_succ, Nat.add_comm, ← List.length_singleton (a := a),
        PiNat.prependWord_apply_length_add]
/-- Shifting `PiNat.prependWord w ω` by `w.length` recovers `ω`. -/
@[simp, grind =] theorem shift_length_prependWord (w : List A) (ω : ℕ → A) :
    shift w.length (PiNat.prependWord w ω) = ω := by
  ext n; rw [shift_apply, PiNat.prependWord_apply_length_add]
end SymbolicBridges

section SymbolicMetric
/-- The symbolic ultrametric $d_X(\omega, \tau) = (\min\{i \ge 1 : \omega_i \ne \tau_i\})^{-1}$ on
one-sided binary sequences $\mathbb{N} \to \mathrm{Bool}$ (equal to $0$ when $\omega = \tau$). -/
def wordSeqDist (ω τ : ℕ → Bool) : ℝ := by
  classical exact if h : ∃ i : ℕ, ω i ≠ τ i then ((Nat.find h + 1 : ℕ) : ℝ)⁻¹ else 0
/-- Definitional expansion of `wordSeqDist`. -/
theorem wordSeqDist_def (ω τ : ℕ → Bool) : wordSeqDist ω τ = by
    classical exact if h : ∃ i : ℕ, ω i ≠ τ i then ((Nat.find h + 1 : ℕ) : ℝ)⁻¹ else 0 := rfl
/-- Explicit value of `wordSeqDist` when `ω` and `τ` differ at some coordinate. -/
theorem wordSeqDist_of_exists_ne {ω τ : ℕ → Bool} (h : ∃ i : ℕ, ω i ≠ τ i) :
    wordSeqDist ω τ = ((Nat.find h + 1 : ℕ) : ℝ)⁻¹ := by
  classical
  change (if h' : ∃ i : ℕ, ω i ≠ τ i then ((Nat.find h' + 1 : ℕ) : ℝ)⁻¹ else 0) = _
  exact dite_eq_left h
/-- Explicit value of `wordSeqDist` when `ω` and `τ` agree at every coordinate. -/
theorem wordSeqDist_of_forall_eq {ω τ : ℕ → Bool} (h : ¬ ∃ i : ℕ, ω i ≠ τ i) :
    wordSeqDist ω τ = 0 := by
  classical
  change (if h' : ∃ i : ℕ, ω i ≠ τ i then ((Nat.find h' + 1 : ℕ) : ℝ)⁻¹ else 0) = 0
  exact dite_eq_right h
/-- The symbolic distance from any sequence to itself is `0`. -/
@[simp] theorem wordSeqDist_self (ω : ℕ → Bool) : wordSeqDist ω ω = 0 :=
  wordSeqDist_of_forall_eq (by simp)
/-- Symmetry of the symbolic metric `wordSeqDist`. -/
theorem wordSeqDist_comm (ω τ : ℕ → Bool) : wordSeqDist ω τ = wordSeqDist τ ω := by
  by_cases h : ∃ i : ℕ, ω i ≠ τ i
  · have h' : ∃ i : ℕ, τ i ≠ ω i := let ⟨i, hi⟩ := h; ⟨i, hi.symm⟩
    rw [wordSeqDist_of_exists_ne h, wordSeqDist_of_exists_ne h']
    have hfind : Nat.find h = Nat.find h' := Nat.find_congr' fun {_} ↦ ne_comm
    rw [hfind]
  · have h' : ¬ ∃ i : ℕ, τ i ≠ ω i := fun ⟨i, hi⟩ ↦ h ⟨i, hi.symm⟩
    rw [wordSeqDist_of_forall_eq h, wordSeqDist_of_forall_eq h']
/-- Nonnegativity of `wordSeqDist`. -/
theorem wordSeqDist_nonneg (ω τ : ℕ → Bool) : 0 ≤ wordSeqDist ω τ := by
  by_cases h : ∃ i : ℕ, ω i ≠ τ i
  · rw [wordSeqDist_of_exists_ne h]; positivity
  · rw [wordSeqDist_of_forall_eq h]
/-- Upper bound `wordSeqDist ω τ ≤ 1` for all binary sequences `ω, τ`. -/
theorem wordSeqDist_le_one (ω τ : ℕ → Bool) : wordSeqDist ω τ ≤ 1 := by
  by_cases h : ∃ i : ℕ, ω i ≠ τ i
  · rw [wordSeqDist_of_exists_ne h]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos (Nat.find h))
  · rw [wordSeqDist_of_forall_eq h]; exact zero_le_one
/-- `wordSeqDist ω τ = 0` holds if and only if `ω = τ`. -/
theorem wordSeqDist_eq_zero_iff {ω τ : ℕ → Bool} : wordSeqDist ω τ = 0 ↔ ω = τ := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ wordSeqDist_self ω⟩
  by_contra hne
  have hex : ∃ i : ℕ, ω i ≠ τ i := Function.ne_iff.mp hne
  rw [wordSeqDist_of_exists_ne hex] at h0
  have hpos : (0 : ℝ) < ((Nat.find hex + 1 : ℕ) : ℝ)⁻¹ := by positivity
  linarith
/-- `0 < wordSeqDist ω τ` holds if and only if `ω ≠ τ`. -/
theorem wordSeqDist_pos_iff {ω τ : ℕ → Bool} : 0 < wordSeqDist ω τ ↔ ω ≠ τ := by
  rw [lt_iff_le_and_ne, and_iff_right (wordSeqDist_nonneg ω τ), ne_eq, eq_comm,
    wordSeqDist_eq_zero_iff]
/-- Strong ultrametric inequality for `wordSeqDist`. -/
theorem wordSeqDist_le_max (ω ρ τ : ℕ → Bool) :
    wordSeqDist ω τ ≤ max (wordSeqDist ω ρ) (wordSeqDist ρ τ) := by
  by_cases hωτ : ∃ i : ℕ, ω i ≠ τ i
  · let k := Nat.find hωτ
    have hk : ω k ≠ τ k := Nat.find_spec hωτ
    by_cases hωρ_k : ω k = ρ k
    · have hρτ_k : ρ k ≠ τ k := fun h ↦ hk (hωρ_k.trans h)
      have hρτ : ∃ i : ℕ, ρ i ≠ τ i := ⟨k, hρτ_k⟩
      have hle : Nat.find hρτ ≤ k := Nat.find_min' hρτ hρτ_k
      rw [wordSeqDist_of_exists_ne hωτ, wordSeqDist_of_exists_ne hρτ]
      exact (inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hle 1)).trans
        (le_max_right _ _)
    · have hωρ : ∃ i : ℕ, ω i ≠ ρ i := ⟨k, hωρ_k⟩
      have hle : Nat.find hωρ ≤ k := Nat.find_min' hωρ hωρ_k
      rw [wordSeqDist_of_exists_ne hωτ, wordSeqDist_of_exists_ne hωρ]
      exact (inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hle 1)).trans
        (le_max_left _ _)
  · rw [wordSeqDist_of_forall_eq hωτ]; exact le_max_of_le_left (wordSeqDist_nonneg ω ρ)
/-- Triangle inequality for `wordSeqDist`. -/
theorem wordSeqDist_triangle (ω ρ τ : ℕ → Bool) :
    wordSeqDist ω τ ≤ wordSeqDist ω ρ + wordSeqDist ρ τ :=
  (wordSeqDist_le_max ω ρ τ).trans
    (max_le_add_of_nonneg (wordSeqDist_nonneg ω ρ) (wordSeqDist_nonneg ρ τ))
/-- For `1 ≤ m`, the open `wordSeqDist`-ball of radius `m⁻¹` around `ω` consists precisely of those
sequences sharing the length-`m` prefix word `prefixWord ω m`. -/
theorem wordSeqDist_lt_inv_iff_prefixWord_eq {ω τ : ℕ → Bool} {m : ℕ} (hm : 1 ≤ m) :
    wordSeqDist ω τ < (m : ℝ)⁻¹ ↔ prefixWord ω m = prefixWord τ m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  refine ⟨fun hlt ↦ ?_, fun heq ↦ ?_⟩
  · refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
    rw [getElem_prefixWord, getElem_prefixWord]
    have him : i < m := by simpa using hi₁
    by_contra hne
    have hex : ∃ j : ℕ, ω j ≠ τ j := ⟨i, hne⟩
    have hfind : Nat.find hex + 1 ≤ m :=
      Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.find_min' hex hne) him)
    have hge : (m : ℝ)⁻¹ ≤ wordSeqDist ω τ := by
      rw [wordSeqDist_of_exists_ne hex]
      exact inv_anti₀ (by positivity) (by exact_mod_cast hfind)
    linarith
  · have hcoord : ∀ i < m, ω i = τ i := fun i hi ↦ by
      have hget := congrArg (fun w : List Bool ↦ w[i]?) heq
      rw [List.getElem?_eq_getElem (by simpa using hi),
        List.getElem?_eq_getElem (by simpa using hi),
        getElem_prefixWord, getElem_prefixWord] at hget
      exact Option.some.inj hget
    by_cases hex : ∃ j : ℕ, ω j ≠ τ j
    · rw [wordSeqDist_of_exists_ne hex]
      have hge : m ≤ Nat.find hex := by
        by_contra hlt
        exact Nat.find_spec hex (hcoord (Nat.find hex) (Nat.lt_of_not_ge hlt))
      exact inv_strictAnti₀ hm_pos (by exact_mod_cast Nat.lt_succ_of_le hge)
    · rw [wordSeqDist_of_forall_eq hex]; exact inv_pos.mpr hm_pos
/-- A subset `U ⊆ ℕ → Bool` is open in the product topology if and only if every point of `U`
admits a positive-radius `wordSeqDist`-ball contained in `U`. -/
theorem isOpen_iff_wordSeqDist {U : Set (ℕ → Bool)} :
    IsOpen U ↔ ∀ ω ∈ U, ∃ r > 0, {τ | wordSeqDist ω τ < r} ⊆ U := by
  refine ⟨fun hU ω hω ↦ ?_, fun hball ↦ isOpen_iff_forall_mem_open.mpr fun ω hω ↦ ?_⟩
  · obtain ⟨I, u, hu, hpi⟩ := isOpen_pi_iff.mp hU ω hω
    let m : ℕ := I.sup id + 1
    refine ⟨(m : ℝ)⁻¹, by positivity, fun τ hτ ↦ hpi fun i hi ↦ ?_⟩
    have hpre := (wordSeqDist_lt_inv_iff_prefixWord_eq (m := m) (Nat.succ_pos _)).mp hτ
    have him : i < m := Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_coe.mp hi))
    have hget := congrArg (fun w : List Bool ↦ w[i]?) hpre
    rw [List.getElem?_eq_getElem (by simpa using him),
      List.getElem?_eq_getElem (by simpa using him),
      getElem_prefixWord, getElem_prefixWord] at hget
    rw [← Option.some.inj hget]; exact (hu i hi).2
  · obtain ⟨r, hr, hsub⟩ := hball ω hω
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr
    let m : ℕ := k + 1
    have hmr : (m : ℝ)⁻¹ < r := by simpa [m, one_div] using hk
    refine ⟨PiNat.wordCylinder (prefixWord ω m), fun τ hτ ↦ hsub ?_,
      PiNat.isOpen_wordCylinder _, ?_⟩
    · have hpre : prefixWord τ m = prefixWord ω m := by
        simpa using mem_wordCylinder_iff_prefixWord.mp hτ
      exact ((wordSeqDist_lt_inv_iff_prefixWord_eq (Nat.succ_pos k)).mpr hpre.symm).trans hmr
    · rw [mem_wordCylinder_iff_prefixWord, length_prefixWord]
/-- Every open `wordSeqDist`-ball is open in the product topology on `ℕ → Bool`. -/
theorem isOpen_wordSeqDist_ball (ω : ℕ → Bool) (r : ℝ) : IsOpen {τ | wordSeqDist ω τ < r} :=
  isOpen_iff_wordSeqDist.mpr fun τ₀ hτ₀ ↦
    ⟨r, (wordSeqDist_nonneg ω τ₀).trans_lt hτ₀, fun τ hτ ↦
      (wordSeqDist_le_max ω τ₀ τ).trans_lt (max_lt hτ₀ hτ)⟩
/-- Neighborhood membership in the product topology on `ℕ → Bool` is characterized by containing a
positive-radius `wordSeqDist`-ball. -/
theorem mem_nhds_iff_wordSeqDist {U : Set (ℕ → Bool)} {ω : ℕ → Bool} :
    U ∈ 𝓝 ω ↔ ∃ r > 0, {τ | wordSeqDist ω τ < r} ⊆ U := by
  rw [mem_nhds_iff]
  refine ⟨fun ⟨V, hVU, hVopen, hωV⟩ ↦ ?_, fun ⟨r, hr, hsub⟩ ↦
    ⟨{τ | wordSeqDist ω τ < r}, hsub, isOpen_wordSeqDist_ball ω r, by simpa using hr⟩⟩
  obtain ⟨r, hr, hball⟩ := isOpen_iff_wordSeqDist.mp hVopen ω hωV
  exact ⟨r, hr, hball.trans hVU⟩
/-- The neighborhood filter `𝓝 ω` of the product topology on `ℕ → Bool` equals the pullback of
`𝓝 (0 : ℝ)` along `wordSeqDist ω`, showing that $d_X$ induces the product topology. -/
theorem nhds_eq_comap_wordSeqDist (ω : ℕ → Bool) :
    𝓝 ω = Filter.comap (wordSeqDist ω) (𝓝 0) := by
  ext U; rw [mem_nhds_iff_wordSeqDist, Filter.mem_comap]
  refine ⟨fun ⟨r, hr, hsub⟩ ↦ ⟨Metric.ball 0 r, Metric.ball_mem_nhds 0 hr, fun τ hτ ↦ hsub ?_⟩,
    fun ⟨V, hV, hpre⟩ ↦ ?_⟩
  · rwa [mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero,
      abs_of_nonneg (wordSeqDist_nonneg ω τ)] at hτ
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV
    refine ⟨r, hr, fun τ hτ ↦ hpre (hball ?_)⟩
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (wordSeqDist_nonneg ω τ)]
end SymbolicMetric

/-! ### 2. One-sided $S$-gap shift $X_S$ -/

section SGapShift
/-- The explicit one-sided binary sequence $0^n 1 0^{s_0} 1 0^{s_1} 1 \dots$ (`false` $= 0$,
`true` $= 1$) with initial zero run of length `n` and subsequent gap sequence `gaps : ℕ → ℕ`. -/
def sGapSeq (n : ℕ) (gaps : ℕ → ℕ) (i : ℕ) : Bool := by
  classical exact decide (∃ k : ℕ, i = n + k + ∑ j ∈ Finset.range k, gaps j)
/-- Definitional expansion of `sGapSeq`. -/
theorem sGapSeq_def (n : ℕ) (gaps : ℕ → ℕ) (i : ℕ) : sGapSeq n gaps i = by
    classical exact decide (∃ k : ℕ, i = n + k + ∑ j ∈ Finset.range k, gaps j) := rfl
/-- Coordinate `i` of `sGapSeq n gaps` is `true` iff `i` is the `k`-th `1`-position for some `k`. -/
@[simp, grind =] theorem sGapSeq_eq_true_iff {n : ℕ} {gaps : ℕ → ℕ} {i : ℕ} :
    sGapSeq n gaps i = true ↔ ∃ k : ℕ, i = n + k + ∑ j ∈ Finset.range k, gaps j := by
  classical
  change decide (∃ k : ℕ, i = n + k + ∑ j ∈ Finset.range k, gaps j) = true ↔ _
  exact @decide_eq_true_iff (∃ k : ℕ, i = n + k + ∑ j ∈ Finset.range k, gaps j) _
/-- Coordinate `i` of `sGapSeq n gaps` is `false` iff `i` avoids all `1`-positions. -/
@[simp, grind =] theorem sGapSeq_eq_false_iff {n : ℕ} {gaps : ℕ → ℕ} {i : ℕ} :
    sGapSeq n gaps i = false ↔ ∀ k : ℕ, i ≠ n + k + ∑ j ∈ Finset.range k, gaps j := by
  rw [Bool.eq_false_iff, ne_eq, sGapSeq_eq_true_iff, not_exists]
/-- When `n = 0`, `sGapSeq 0 gaps` starts with `true` at coordinate `0`. -/
@[simp] theorem sGapSeq_zero_head (gaps : ℕ → ℕ) : sGapSeq 0 gaps 0 = true :=
  sGapSeq_eq_true_iff.mpr ⟨0, by simp⟩
/-- When the initial zero run is `n + 1`, `sGapSeq (n + 1) gaps` starts with `false`. -/
@[simp] theorem sGapSeq_succ_head (n : ℕ) (gaps : ℕ → ℕ) : sGapSeq (n + 1) gaps 0 = false :=
  sGapSeq_eq_false_iff.mpr fun _ ↦ by omega
/-- Shifting `sGapSeq 0 gaps` by `1` exposes `sGapSeq (gaps 0) (fun k ↦ gaps (k + 1))`. -/
@[simp] theorem shift_one_sGapSeq_zero (gaps : ℕ → ℕ) :
    shift 1 (sGapSeq 0 gaps) = sGapSeq (gaps 0) (fun k ↦ gaps (k + 1)) := by
  ext i; rw [Bool.eq_iff_iff, shift_apply, sGapSeq_eq_true_iff, sGapSeq_eq_true_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨m, hm⟩ ↦ ⟨m + 1, ?_⟩⟩
  · cases k with
    | zero => simp at hk
    | succ m => rw [Finset.sum_range_succ'] at hk; exact ⟨m, by omega⟩
  · rw [Finset.sum_range_succ']; omega
/-- Shifting `sGapSeq (n + 1) gaps` by `1` decrements the initial zero run from `n + 1` to `n`. -/
@[simp] theorem shift_one_sGapSeq_succ (n : ℕ) (gaps : ℕ → ℕ) :
    shift 1 (sGapSeq (n + 1) gaps) = sGapSeq n gaps := by
  ext i; rw [Bool.eq_iff_iff, shift_apply, sGapSeq_eq_true_iff, sGapSeq_eq_true_iff]
  exact exists_congr fun _ ↦ by omega
/-- `sGapSeq 0 gaps` equals `PiNat.prependWord [true]` applied to its shifted tail. -/
theorem sGapSeq_zero_eq_prependWord_true (gaps : ℕ → ℕ) :
    sGapSeq 0 gaps = PiNat.prependWord [true] (sGapSeq (gaps 0) (fun k ↦ gaps (k + 1))) := by
  ext i; cases i with
  | zero => rw [sGapSeq_zero_head, PiNat.prependWord_apply_of_lt (by simp)]; rfl
  | succ i =>
    have hsh := congrFun (shift_one_sGapSeq_zero gaps) i
    rw [shift_apply, Nat.add_comm 1 i] at hsh
    rw [hsh, Nat.add_comm, ← List.length_singleton (a := true), PiNat.prependWord_apply_length_add]
/-- `sGapSeq n gaps` equals `n` copies of `false` prepended to `sGapSeq 0 gaps`. -/
theorem sGapSeq_eq_prependWord_replicate (n : ℕ) (gaps : ℕ → ℕ) :
    sGapSeq n gaps = PiNat.prependWord (List.replicate n false) (sGapSeq 0 gaps) := by
  induction n with
  | zero => simp
  | succ n ih =>
    change sGapSeq (n + 1) gaps =
      PiNat.prependWord ([false] ++ List.replicate n false) (sGapSeq 0 gaps)
    rw [PiNat.prependWord_append, ← ih]; ext i; cases i with
    | zero => rw [sGapSeq_succ_head, PiNat.prependWord_apply_of_lt (by simp)]; rfl
    | succ i =>
      have hsh := congrFun (shift_one_sGapSeq_succ n gaps) i
      rw [shift_apply, Nat.add_comm 1 i] at hsh
      rw [hsh, Nat.add_comm, ← List.length_singleton (a := false),
        PiNat.prependWord_apply_length_add]
/-- `sGapSeq n gaps` starts with `0^n 1` followed by `sGapSeq (gaps 0) (gaps ∘ succ)`. -/
theorem sGapSeq_eq_prependWord_block (n : ℕ) (gaps : ℕ → ℕ) :
    sGapSeq n gaps = PiNat.prependWord (List.replicate n false ++ [true])
      (sGapSeq (gaps 0) (fun k ↦ gaps (k + 1))) := by
  rw [PiNat.prependWord_append, ← sGapSeq_zero_eq_prependWord_true,
    ← sGapSeq_eq_prependWord_replicate]
/-- Prepending `0^s 1` to `sGapSeq n gaps` yields `sGapSeq s (PiNat.prependWord [n] gaps)`. -/
theorem prependWord_block_sGapSeq (s n : ℕ) (gaps : ℕ → ℕ) :
    PiNat.prependWord (List.replicate s false ++ [true]) (sGapSeq n gaps) =
      sGapSeq s (PiNat.prependWord [n] gaps) := by
  rw [sGapSeq_eq_prependWord_block s (PiNat.prependWord [n] gaps)]
  have h0 : PiNat.prependWord [n] gaps 0 = n := by
    rw [PiNat.prependWord_apply_of_lt (by simp)]; rfl
  have htail : (fun k ↦ PiNat.prependWord [n] gaps (k + 1)) = gaps := by
    ext k; rw [Nat.add_comm, ← List.length_singleton (a := n), PiNat.prependWord_apply_length_add]
  rw [h0, htail]
/-- The dense shift-invariant seed generating the one-sided $S$-gap shift $X_S$: sequences of the
form $0^n 1 0^{s_0} 1 0^{s_1} 1 \dots$ with $s_k \in S$ for all $k$, and $n \le \sup S$ whenever
$S$ is finite. -/
def sGapSeed (S : Set ℕ) : Set (ℕ → Bool) :=
  {ω | ∃ (n : ℕ) (gaps : ℕ → ℕ),
    (∀ k, gaps k ∈ S) ∧ (S.Finite → n ≤ sSup S) ∧ ω = sGapSeq n gaps}
/-- Definitional expansion of `sGapSeed`. -/
theorem sGapSeed_def (S : Set ℕ) : sGapSeed S = {ω | ∃ (n : ℕ) (gaps : ℕ → ℕ),
    (∀ k, gaps k ∈ S) ∧ (S.Finite → n ≤ sSup S) ∧ ω = sGapSeq n gaps} := rfl
/-- Membership characterization for `sGapSeed S`. -/
@[simp, grind =] theorem mem_sGapSeed_iff {S : Set ℕ} {ω : ℕ → Bool} :
    ω ∈ sGapSeed S ↔ ∃ (n : ℕ) (gaps : ℕ → ℕ),
      (∀ k, gaps k ∈ S) ∧ (S.Finite → n ≤ sSup S) ∧ ω = sGapSeq n gaps := Iff.rfl
/-- For the empty gap set, `sGapSeed ∅` is empty. -/
@[simp] theorem sGapSeed_empty : sGapSeed ∅ = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun _ ⟨_, _, hgaps, _, _⟩ ↦ hgaps 0
/-- Whenever `S` is nonempty, `sGapSeed S` is nonempty. -/
theorem sGapSeed_nonempty {S : Set ℕ} (hS : S.Nonempty) : (sGapSeed S).Nonempty := by
  rcases hS with ⟨s₀, hs₀⟩
  exact ⟨sGapSeq s₀ (fun _ ↦ s₀), s₀, fun _ ↦ s₀, fun _ ↦ hs₀,
    fun hfin ↦ le_csSup hfin.bddAbove hs₀, rfl⟩
/-- `sGapSeed S` is invariant under the unit left shift `shift 1`. -/
theorem mapsTo_shift_sGapSeed (S : Set ℕ) : MapsTo (shift (1 : ℕ)) (sGapSeed S) (sGapSeed S) := by
  rintro _ ⟨n, gaps, hgaps, hn, rfl⟩
  cases n with
  | zero =>
    rw [shift_one_sGapSeq_zero]
    exact ⟨gaps 0, fun k ↦ gaps (k + 1), fun k ↦ hgaps (k + 1),
      fun hfin ↦ le_csSup hfin.bddAbove (hgaps 0), rfl⟩
  | succ m =>
    rw [shift_one_sGapSeq_succ]
    exact ⟨m, gaps, hgaps, fun hfin ↦ Nat.le_of_succ_le (hn hfin), rfl⟩
/-- `sGapSeed S` is invariant under `shift m` for every `m : ℕ`. -/
theorem mapsTo_shift_nat_sGapSeed (S : Set ℕ) (m : ℕ) :
    MapsTo (shift m) (sGapSeed S) (sGapSeed S) :=
  mapsTo_shift_of_mapsTo_one (mapsTo_shift_sGapSeed S) m
/-- The one-sided **$S$-gap subshift** $X_S \subseteq \mathbb{N} \to \mathrm{Bool}$, defined as the
topological closure of `sGapSeed S`. -/
def sGapSubshift (S : Set ℕ) : Subshift Bool ℕ :=
  Subshift.ofInvariantClosure (sGapSeed S) (mapsTo_shift_nat_sGapSeed S)
/-- Definitional expansion of `sGapSubshift`. -/
theorem sGapSubshift_def (S : Set ℕ) :
    sGapSubshift S = Subshift.ofInvariantClosure (sGapSeed S) (mapsTo_shift_nat_sGapSeed S) := rfl
/-- The underlying configuration set of `sGapSubshift S` is `closure (sGapSeed S)`. -/
@[simp, norm_cast] theorem coe_sGapSubshift (S : Set ℕ) :
    ((sGapSubshift S : Subshift Bool ℕ) : Set (ℕ → Bool)) = closure (sGapSeed S) := rfl
/-- Membership in `sGapSubshift S` coincides with membership in `closure (sGapSeed S)`. -/
@[simp, grind =] theorem mem_sGapSubshift_iff {S : Set ℕ} {ω : ℕ → Bool} :
    ω ∈ sGapSubshift S ↔ ω ∈ closure (sGapSeed S) := Iff.rfl
/-- Every seed configuration belongs to `sGapSubshift S`. -/
theorem sGapSeed_subset_sGapSubshift (S : Set ℕ) :
    sGapSeed S ⊆ (sGapSubshift S : Set (ℕ → Bool)) := subset_closure
/-- When `S` is nonempty, `sGapSubshift S` is nonempty. -/
theorem sGapSubshift_nonempty {S : Set ℕ} (hS : S.Nonempty) :
    ((sGapSubshift S : Subshift Bool ℕ) : Set (ℕ → Bool)).Nonempty :=
  (sGapSeed_nonempty hS).closure
/-- Over a discrete alphabet, taking the topological closure in `ℕ → A` preserves `prefixLanguage`
because word cylinders `PiNat.wordCylinder w` are open. -/
@[simp] theorem prefixLanguage_closure {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (X : Set (ℕ → A)) : prefixLanguage (closure X) = prefixLanguage X := by
  refine Subset.antisymm ?_ (prefixLanguage_mono subset_closure)
  rintro w ⟨z, hz, hpre⟩
  obtain ⟨ω, hω_cyl, hωX⟩ := mem_closure_iff.mp hz (PiNat.wordCylinder w)
    (PiNat.isOpen_wordCylinder w) (mem_wordCylinder_iff_prefixWord.mpr hpre)
  exact ⟨ω, hωX, mem_wordCylinder_iff_prefixWord.mp hω_cyl⟩
/-- The prefix language of `sGapSubshift S` coincides with the prefix language of `sGapSeed S`. -/
theorem prefixLanguage_sGapSubshift_eq_seed (S : Set ℕ) :
    prefixLanguage (sGapSubshift S : Set (ℕ → Bool)) = prefixLanguage (sGapSeed S) := by
  rw [coe_sGapSubshift, prefixLanguage_closure]
/-- A finite word belongs to `prefixLanguage (sGapSubshift S)` iff it occurs as the prefix of some
explicit seed configuration in `sGapSeed S`. -/
theorem mem_prefixLanguage_sGapSubshift_iff {S : Set ℕ} {w : List Bool} :
    w ∈ prefixLanguage (sGapSubshift S : Set (ℕ → Bool)) ↔
      ∃ ω ∈ sGapSeed S, prefixWord ω w.length = w := by
  rw [prefixLanguage_sGapSubshift_eq_seed, mem_prefixLanguage_iff]
end SGapShift

/-! ### 3. Allowable finite words $\mathcal{L}_n(Y)$ and Climenhaga--Thompson decomposition -/

section SubshiftLangFinset
/-- The finite set $\mathcal{L}_n(Y)$ of allowable finite words of length `n` in `Y`. -/
def subshiftLangFinset (Y : Subshift Bool ℕ) (n : ℕ) : Finset (List Bool) := by
  classical exact (Dynamics.wordsOfLengthFinset Bool n).filter fun w ↦
    w ∈ prefixLanguage (Y : Set (ℕ → Bool))
/-- Definitional expansion of `subshiftLangFinset`. -/
theorem subshiftLangFinset_def (Y : Subshift Bool ℕ) (n : ℕ) : subshiftLangFinset Y n = by
    classical exact (Dynamics.wordsOfLengthFinset Bool n).filter fun w ↦
      w ∈ prefixLanguage (Y : Set (ℕ → Bool)) := rfl
/-- Membership characterization for `subshiftLangFinset Y n`. -/
@[simp, grind =] theorem mem_subshiftLangFinset_iff {Y : Subshift Bool ℕ} {n : ℕ} {w : List Bool} :
    w ∈ subshiftLangFinset Y n ↔ w.length = n ∧ w ∈ prefixLanguage (Y : Set (ℕ → Bool)) := by
  classical
  change w ∈ (Dynamics.wordsOfLengthFinset Bool n).filter _ ↔ _
  rw [Finset.mem_filter, Dynamics.mem_wordsOfLengthFinset_iff]
/-- Every length-`n` prefix of a configuration in `Y` lies in `subshiftLangFinset Y n`. -/
theorem prefixWord_mem_subshiftLangFinset {Y : Subshift Bool ℕ} {ω : ℕ → Bool} (hω : ω ∈ Y)
    (n : ℕ) : prefixWord ω n ∈ subshiftLangFinset Y n :=
  mem_subshiftLangFinset_iff.mpr ⟨length_prefixWord ω n, prefixWord_mem_prefixLanguage hω n⟩
/-- When `Y` is nonempty, `subshiftLangFinset Y 0` is the singleton `{[]}`. -/
@[simp] theorem subshiftLangFinset_zero {Y : Subshift Bool ℕ} (hY : (Y : Set (ℕ → Bool)).Nonempty) :
    subshiftLangFinset Y 0 = {[]} := by
  ext w; rw [mem_subshiftLangFinset_iff, Finset.mem_singleton, List.length_eq_zero_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ nil_mem_prefixLanguage_iff.mpr hY⟩⟩
/-- When `Y` is nonempty, `subshiftLangFinset Y n` is nonempty for every `n : ℕ`. -/
theorem subshiftLangFinset_nonempty {Y : Subshift Bool ℕ} (hY : (Y : Set (ℕ → Bool)).Nonempty)
    (n : ℕ) : (subshiftLangFinset Y n).Nonempty := by
  rcases hY with ⟨ω, hω⟩; exact ⟨prefixWord ω n, prefixWord_mem_subshiftLangFinset hω n⟩
/-- Taking the first `m` letters of `w ∈ subshiftLangFinset Y (m + k)` lands in
`subshiftLangFinset Y m`. -/
theorem take_mem_subshiftLangFinset {Y : Subshift Bool ℕ} {m k : ℕ} {w : List Bool}
    (hw : w ∈ subshiftLangFinset Y (m + k)) : w.take m ∈ subshiftLangFinset Y m := by
  rcases mem_subshiftLangFinset_iff.mp hw with ⟨hlen, hwL⟩
  exact mem_subshiftLangFinset_iff.mpr
    ⟨by simp [hlen], mem_prefixLanguage_of_isPrefix (List.take_prefix m w) hwL⟩
/-- Dropping the first `m` letters of `w ∈ subshiftLangFinset Y (m + k)` lands in
`subshiftLangFinset Y k` by shift invariance of `Y`. -/
theorem drop_mem_subshiftLangFinset {Y : Subshift Bool ℕ} {m k : ℕ} {w : List Bool}
    (hw : w ∈ subshiftLangFinset Y (m + k)) : w.drop m ∈ subshiftLangFinset Y k := by
  rcases mem_subshiftLangFinset_iff.mp hw with ⟨hlen, y, hy, hpre⟩
  rw [hlen, prefixWord_add] at hpre
  have hdrop : w.drop m = prefixWord (shift m y) k := by
    rw [← hpre, List.drop_left' (length_prefixWord y m)]
  rw [hdrop]; exact prefixWord_mem_subshiftLangFinset (Y.mapsTo m hy) k
/-- Left factor membership: if `u ++ v ∈ subshiftLangFinset Y (m + k)` and `u.length = m`, then
`u ∈ subshiftLangFinset Y m`. -/
theorem left_mem_subshiftLangFinset_of_append {Y : Subshift Bool ℕ} {m k : ℕ} {u v : List Bool}
    (huv : u ++ v ∈ subshiftLangFinset Y (m + k)) (hu : u.length = m) :
    u ∈ subshiftLangFinset Y m := by
  have htake := take_mem_subshiftLangFinset huv; rwa [List.take_left' hu] at htake
/-- Right factor membership: if `u ++ v ∈ subshiftLangFinset Y (m + k)` and `u.length = m`, then
`v ∈ subshiftLangFinset Y k`. -/
theorem right_mem_subshiftLangFinset_of_append {Y : Subshift Bool ℕ} {m k : ℕ} {u v : List Bool}
    (huv : u ++ v ∈ subshiftLangFinset Y (m + k)) (hu : u.length = m) :
    v ∈ subshiftLangFinset Y k := by
  have hdrop := drop_mem_subshiftLangFinset huv; rwa [List.drop_left' hu] at hdrop
/-- One-step extension partition: `u ∈ subshiftLangFinset Y m` holds iff at least one of
`u ++ [false]` or `u ++ [true]` belongs to `subshiftLangFinset Y (m + 1)`. -/
theorem subshiftLangFinset_succ_partition {Y : Subshift Bool ℕ} {m : ℕ} {u : List Bool} :
    u ∈ subshiftLangFinset Y m ↔
      u ++ [false] ∈ subshiftLangFinset Y (m + 1) ∨
        u ++ [true] ∈ subshiftLangFinset Y (m + 1) := by
  refine ⟨fun hu ↦ ?_, fun h ↦ ?_⟩
  · rcases mem_subshiftLangFinset_iff.mp hu with ⟨hlen, y, hy, hpre⟩
    rw [hlen] at hpre
    have hsucc : u ++ [y m] ∈ subshiftLangFinset Y (m + 1) := by
      rw [← hpre, ← prefixWord_succ]; exact prefixWord_mem_subshiftLangFinset hy (m + 1)
    cases hym : y m <;> rw [hym] at hsucc
    · exact .inl hsucc
    · exact .inr hsucc
  · rcases h with hf | ht
    · exact left_mem_subshiftLangFinset_of_append hf
        (by simpa using (mem_subshiftLangFinset_iff.mp hf).1)
    · exact left_mem_subshiftLangFinset_of_append ht
        (by simpa using (mem_subshiftLangFinset_iff.mp ht).1)
/-- Disjointness of the `u ++ [false]` and `u ++ [true]` prefix-extension slices in
`subshiftLangFinset Y n`. -/
theorem disjoint_filter_prefix_append_bool (Y : Subshift Bool ℕ) (n : ℕ) (u : List Bool) :
    Disjoint ((subshiftLangFinset Y n).filter fun w ↦ u ++ [false] <+: w)
      ((subshiftLangFinset Y n).filter fun w ↦ u ++ [true] <+: w) := by
  refine Finset.disjoint_left.mpr fun w hwf hwt ↦ ?_
  rcases (Finset.mem_filter.mp hwf).2 with ⟨rf, hrf⟩
  rcases (Finset.mem_filter.mp hwt).2 with ⟨rt, hrt⟩
  rw [List.append_assoc, List.singleton_append] at hrf hrt
  exact Bool.false_ne_true (List.cons.inj (List.append_cancel_left (hrf.trans hrt.symm))).1
/-- Every word `w ∈ subshiftLangFinset Y (m + 1 + k)` having `u` (of length `m`) as a prefix
extends either `u ++ [false]` or `u ++ [true]`. -/
theorem filter_prefix_subshiftLangFinset_succ {Y : Subshift Bool ℕ} {m k : ℕ} {u : List Bool}
    (hu : u.length = m) :
    ((subshiftLangFinset Y (m + 1 + k)).filter fun w ↦ u <+: w) =
      ((subshiftLangFinset Y (m + 1 + k)).filter fun w ↦ u ++ [false] <+: w) ∪
        ((subshiftLangFinset Y (m + 1 + k)).filter fun w ↦ u ++ [true] <+: w) := by
  ext w; simp only [Finset.mem_filter, Finset.mem_union]
  refine ⟨fun ⟨hw, t, hwt⟩ ↦ ?_, fun h ↦ h.elim
    (fun ⟨hw, hp⟩ ↦ ⟨hw, (List.prefix_append u [false]).trans hp⟩)
    (fun ⟨hw, hp⟩ ↦ ⟨hw, (List.prefix_append u [true]).trans hp⟩)⟩
  have hlen : (u ++ t).length = m + 1 + k := hwt ▸ (mem_subshiftLangFinset_iff.mp hw).1
  cases t with
  | nil => rw [List.append_nil, hu] at hlen; omega
  | cons b rest =>
    have hpre : u ++ [b] <+: w := ⟨rest, by simpa [List.append_assoc] using hwt⟩
    cases b
    · exact .inl ⟨hw, hpre⟩
    · exact .inr ⟨hw, hpre⟩
/-- Finite-additivity identity splitting sums over extensions of `u` (of length `m`) in
`subshiftLangFinset Y (m + 1 + k)` into extensions of `u ++ [false]` and `u ++ [true]`. -/
theorem sum_filter_prefix_subshiftLangFinset_succ {M : Type*} [AddCommMonoid M]
    {Y : Subshift Bool ℕ} {m k : ℕ} {u : List Bool} (hu : u.length = m) (f : List Bool → M) :
    ∑ w ∈ (subshiftLangFinset Y (m + 1 + k)).filter (fun w ↦ u <+: w), f w =
      (∑ w ∈ (subshiftLangFinset Y (m + 1 + k)).filter (fun w ↦ u ++ [false] <+: w), f w) +
        (∑ w ∈ (subshiftLangFinset Y (m + 1 + k)).filter (fun w ↦ u ++ [true] <+: w), f w) := by
  rw [filter_prefix_subshiftLangFinset_succ hu,
    Finset.sum_union (disjoint_filter_prefix_append_bool Y (m + 1 + k) u)]
/-- Submultiplicative block splitting $\mathcal{L}_{kn}(Y) \subseteq (\mathcal{L}_n(Y))^k$: every
word `w ∈ subshiftLangFinset Y (k * n)` factors as `(List.ofFn ws).flatten` with each `ws i` in
`subshiftLangFinset Y n`. -/
theorem exists_ofFn_flatten_of_mem_subshiftLangFinset {Y : Subshift Bool ℕ} {k n : ℕ}
    {w : List Bool} (hw : w ∈ subshiftLangFinset Y (k * n)) :
    ∃ ws : Fin k → List Bool, (∀ i, ws i ∈ subshiftLangFinset Y n) ∧
      (List.ofFn ws).flatten = w := by
  induction k generalizing w with
  | zero =>
    rw [Nat.zero_mul] at hw
    have hnil : w = [] := List.length_eq_zero_iff.mp (mem_subshiftLangFinset_iff.mp hw).1
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, by simp [hnil]⟩
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_comm] at hw
    obtain ⟨ws', hws', hflat'⟩ := ih (drop_mem_subshiftLangFinset hw)
    refine ⟨Fin.cons (w.take n) ws', fun i ↦ Fin.cases (take_mem_subshiftLangFinset hw) hws' i, ?_⟩
    rw [List.ofFn_succ, Fin.cons_zero]
    simp only [Fin.cons_succ, List.flatten_cons, hflat', List.take_append_drop]
/-- Cardinality of `subshiftLangFinset Y n` equals `Y.wordComplexity n`. -/
theorem card_subshiftLangFinset_eq_wordComplexity (Y : Subshift Bool ℕ) (n : ℕ) :
    (subshiftLangFinset Y n).card = Y.wordComplexity n := by
  rw [Subshift.wordComplexity_eq, wordComplexity_def]
  have himg : (subshiftLangFinset Y n : Set (List Bool)) =
      (List.ofFn : (Fin n → Bool) → List Bool) '' prefixBlocks (Y : Set (ℕ → Bool)) n := by
    ext w; simp only [Finset.mem_coe, mem_subshiftLangFinset_iff, mem_image, mem_prefixBlocks_iff]
    refine ⟨fun ⟨hlen, y, hy, hpre⟩ ↦ ⟨fun i ↦ y i.1, ⟨y, hy, rfl⟩, ?_⟩, ?_⟩
    · rw [← prefixWord_def]; simpa [hlen] using hpre
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨List.length_ofFn, y, hy, by simp [prefixWord_def]⟩
  rw [← Set.ncard_coe_finset, himg, Set.ncard_image_of_injective _ List.ofFn_injective,
    Nat.card_coe_set_eq]
/-- The finite set $\mathcal{L}_n(X_S)$ of allowable finite words of length `n` in `sGapSubshift S`.
-/
def sGapLangFinset (S : Set ℕ) (n : ℕ) : Finset (List Bool) := subshiftLangFinset (sGapSubshift S) n
/-- Definitional expansion of `sGapLangFinset`. -/
theorem sGapLangFinset_def (S : Set ℕ) (n : ℕ) :
    sGapLangFinset S n = subshiftLangFinset (sGapSubshift S) n := rfl
/-- Membership characterization for `sGapLangFinset S n`. -/
@[simp, grind =] theorem mem_sGapLangFinset_iff {S : Set ℕ} {n : ℕ} {w : List Bool} :
    w ∈ sGapLangFinset S n ↔
      w.length = n ∧ w ∈ prefixLanguage (sGapSubshift S : Set (ℕ → Bool)) :=
  mem_subshiftLangFinset_iff
/-- When `S` is nonempty, `sGapLangFinset S 0 = {[]}`. -/
@[simp] theorem sGapLangFinset_zero {S : Set ℕ} (hS : S.Nonempty) : sGapLangFinset S 0 = {[]} :=
  subshiftLangFinset_zero (sGapSubshift_nonempty hS)
/-- When `S` is nonempty, `sGapLangFinset S n` is nonempty for all `n : ℕ`. -/
theorem sGapLangFinset_nonempty {S : Set ℕ} (hS : S.Nonempty) (n : ℕ) :
    (sGapLangFinset S n).Nonempty := subshiftLangFinset_nonempty (sGapSubshift_nonempty hS) n
end SubshiftLangFinset

section ClimenhagaThompson
/-- A single $S$-gap core block $0^s 1$, represented as `List.replicate s false ++ [true]`. -/
def sGapBlock (s : ℕ) : List Bool := List.replicate s false ++ [true]
/-- Definitional expansion of `sGapBlock`. -/
theorem sGapBlock_def (s : ℕ) : sGapBlock s = List.replicate s false ++ [true] := rfl
/-- `sGapBlock s` has length `s + 1`. -/
@[simp, grind =] theorem length_sGapBlock (s : ℕ) : (sGapBlock s).length = s + 1 := by
  simp [sGapBlock]
/-- Every `sGapBlock s` is nonempty. -/
theorem sGapBlock_ne_nil (s : ℕ) : sGapBlock s ≠ [] := by simp [sGapBlock]
/-- Left-cancellation and head-uniqueness for `sGapBlock`: `sGapBlock s₁ ++ w₁ = sGapBlock s₂ ++ w₂`
if and only if `s₁ = s₂` and `w₁ = w₂`. -/
@[simp] theorem sGapBlock_append_inj {s₁ s₂ : ℕ} {w₁ w₂ : List Bool} :
    sGapBlock s₁ ++ w₁ = sGapBlock s₂ ++ w₂ ↔ s₁ = s₂ ∧ w₁ = w₂ := by
  refine ⟨fun heq ↦ ?_, fun ⟨hs, hw⟩ ↦ by rw [hs, hw]⟩
  have hs : s₁ = s₂ := by
    rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
    · have hget := congrArg (fun u : List Bool ↦ u[s₁]?) heq
      have hleft : (sGapBlock s₁ ++ w₁)[s₁]? = some true := by
        rw [sGapBlock_def, List.append_assoc, List.getElem?_append_right (by simp),
          List.length_replicate, Nat.sub_self]; rfl
      have hright : (sGapBlock s₂ ++ w₂)[s₁]? = some false := by
        rw [sGapBlock_def, List.append_assoc, List.getElem?_append_left (by simp [hlt]),
          List.getElem?_replicate, ite_eq_left hlt]
      rw [hleft, hright] at hget; cases hget
    · rfl
    · have hget := congrArg (fun u : List Bool ↦ u[s₂]?) heq
      have hleft : (sGapBlock s₁ ++ w₁)[s₂]? = some false := by
        rw [sGapBlock_def, List.append_assoc, List.getElem?_append_left (by simp [hgt]),
          List.getElem?_replicate, ite_eq_left hgt]
      have hright : (sGapBlock s₂ ++ w₂)[s₂]? = some true := by
        rw [sGapBlock_def, List.append_assoc, List.getElem?_append_right (by simp),
          List.length_replicate, Nat.sub_self]; rfl
      rw [hleft, hright] at hget; cases hget
  subst hs; exact ⟨rfl, List.append_cancel_left heq⟩
/-- `sGapBlock` is injective. -/
theorem sGapBlock_injective : Injective sGapBlock := fun s₁ s₂ h ↦
  (sGapBlock_append_inj.mp (by simpa using h : sGapBlock s₁ ++ [] = sGapBlock s₂ ++ [])).1
/-- Concatenation of a finite list of core blocks $0^{s_1} 1 0^{s_2} 1 \dots 0^{s_k} 1$ (empty word
when `gs = []`). -/
def sGapCoreWord (gs : List ℕ) : List Bool := (gs.map sGapBlock).flatten
/-- Definitional expansion of `sGapCoreWord`. -/
theorem sGapCoreWord_def (gs : List ℕ) : sGapCoreWord gs = (gs.map sGapBlock).flatten := rfl
/-- `sGapCoreWord []` is the empty word `[]`. -/
@[simp, grind =] theorem sGapCoreWord_nil : sGapCoreWord [] = [] := rfl
/-- Cons expansion of `sGapCoreWord`. -/
@[simp, grind =] theorem sGapCoreWord_cons (s : ℕ) (gs : List ℕ) :
    sGapCoreWord (s :: gs) = sGapBlock s ++ sGapCoreWord gs := rfl
/-- Singleton evaluation of `sGapCoreWord`. -/
@[grind =] theorem sGapCoreWord_singleton (s : ℕ) : sGapCoreWord [s] = sGapBlock s := by
  simp [sGapCoreWord]
/-- `sGapCoreWord` converts list concatenation to word concatenation. -/
@[simp, grind =] theorem sGapCoreWord_append (gs₁ gs₂ : List ℕ) :
    sGapCoreWord (gs₁ ++ gs₂) = sGapCoreWord gs₁ ++ sGapCoreWord gs₂ := by simp [sGapCoreWord]
/-- `sGapCoreWord gs` is empty if and only if `gs` is empty. -/
@[simp, grind =] theorem sGapCoreWord_eq_nil_iff {gs : List ℕ} :
    sGapCoreWord gs = [] ↔ gs = [] := by
  cases gs with | nil => simp | cons s gs => simp [sGapBlock_ne_nil]
/-- Length of `sGapCoreWord gs` equals `∑ (s + 1)` over `s ∈ gs`. -/
theorem length_sGapCoreWord (gs : List ℕ) :
    (sGapCoreWord gs).length = (gs.map (· + 1)).sum := by
  induction gs with | nil => simp | cons s gs ih => simp [ih, Nat.add_comm]
/-- **Unique block factorization of core words**: `sGapCoreWord` is injective on `List ℕ`. -/
theorem sGapCoreWord_injective : Injective sGapCoreWord := by
  intro gs₁; induction gs₁ with
  | nil => intro gs₂ h; exact (sGapCoreWord_eq_nil_iff.mp h.symm).symm
  | cons s₁ gs₁ ih =>
    intro gs₂ h; cases gs₂ with
    | nil => exact False.elim (sGapBlock_ne_nil s₁ (List.append_eq_nil_iff.mp h).1)
    | cons s₂ gs₂ =>
      rw [sGapCoreWord_cons, sGapCoreWord_cons, sGapBlock_append_inj] at h
      rw [h.1, ih h.2]
/-- Multiplicative `Dynamics.wordProd` evaluation on `List.replicate n b`. -/
@[simp, grind =] theorem wordProd_replicate {M : Type*} [CommMonoid M] (r : Bool → M) (n : ℕ)
    (b : Bool) : Dynamics.wordProd r (List.replicate n b) = r b ^ n := by
  induction n with | zero => simp | succ n ih => rw [List.replicate_succ, Dynamics.wordProd_cons,
    ih, pow_succ']
/-- Multiplicative `Dynamics.wordProd` evaluation on a core block `sGapBlock s`. -/
@[simp, grind =] theorem wordProd_sGapBlock {M : Type*} [CommMonoid M] (r : Bool → M) (s : ℕ) :
    Dynamics.wordProd r (sGapBlock s) = r false ^ s * r true := by
  rw [sGapBlock_def, Dynamics.wordProd_append, wordProd_replicate, Dynamics.wordProd_singleton]
/-- Multiplicative `Dynamics.wordProd` evaluation on `sGapCoreWord gs`. -/
@[simp, grind =] theorem wordProd_sGapCoreWord {M : Type*} [CommMonoid M] (r : Bool → M)
    (gs : List ℕ) :
    Dynamics.wordProd r (sGapCoreWord gs) = (gs.map fun s ↦ r false ^ s * r true).prod := by
  induction gs with | nil => simp | cons s gs ih => simp [ih]
/-- The Climenhaga--Thompson core language $\mathcal{G}(S)$: all finite concatenations
$0^{s_1} 1 \dots 0^{s_k} 1$ with $s_i \in S$ (including the empty word for $k = 0$). -/
def sGapCoreLang (S : Set ℕ) : Set (List Bool) :=
  {w | ∃ gs : List ℕ, (∀ s ∈ gs, s ∈ S) ∧ w = sGapCoreWord gs}
/-- Definitional expansion of `sGapCoreLang`. -/
theorem sGapCoreLang_def (S : Set ℕ) :
    sGapCoreLang S = {w | ∃ gs : List ℕ, (∀ s ∈ gs, s ∈ S) ∧ w = sGapCoreWord gs} := rfl
/-- Membership characterization for `sGapCoreLang S`. -/
@[simp, grind =] theorem mem_sGapCoreLang_iff {S : Set ℕ} {w : List Bool} :
    w ∈ sGapCoreLang S ↔ ∃ gs : List ℕ, (∀ s ∈ gs, s ∈ S) ∧ w = sGapCoreWord gs := Iff.rfl
/-- The empty word belongs to `sGapCoreLang S`. -/
theorem nil_mem_sGapCoreLang (S : Set ℕ) : [] ∈ sGapCoreLang S := ⟨[], by simp, rfl⟩
/-- Every block `sGapBlock s` with `s ∈ S` belongs to `sGapCoreLang S`. -/
theorem sGapBlock_mem_sGapCoreLang {S : Set ℕ} {s : ℕ} (hs : s ∈ S) :
    sGapBlock s ∈ sGapCoreLang S := ⟨[s], by simpa using hs, (sGapCoreWord_singleton s).symm⟩
/-- `sGapCoreLang S` is closed under word concatenation. -/
theorem append_mem_sGapCoreLang {S : Set ℕ} {u v : List Bool}
    (hu : u ∈ sGapCoreLang S) (hv : v ∈ sGapCoreLang S) : u ++ v ∈ sGapCoreLang S := by
  rcases hu with ⟨gs₁, h₁, rfl⟩; rcases hv with ⟨gs₂, h₂, rfl⟩
  exact ⟨gs₁ ++ gs₂, fun s hs ↦ (List.mem_append.mp hs).elim (h₁ s) (h₂ s),
    (sGapCoreWord_append gs₁ gs₂).symm⟩
private theorem exists_sGapSeq_of_sGapCoreWord {S : Set ℕ} (gs : List ℕ) (hgs : ∀ s ∈ gs, s ∈ S)
    {g₀ : ℕ} (hg₀ : g₀ ∈ S) {gaps : ℕ → ℕ} (hgaps : ∀ k, gaps k ∈ S) :
    ∃ (g₁ : ℕ) (gaps₁ : ℕ → ℕ), g₁ ∈ S ∧ (∀ k, gaps₁ k ∈ S) ∧
      PiNat.prependWord (sGapCoreWord gs) (sGapSeq g₀ gaps) = sGapSeq g₁ gaps₁ := by
  induction gs with
  | nil => exact ⟨g₀, gaps, hg₀, hgaps, by simp⟩
  | cons s gs ih =>
    obtain ⟨g₁, gaps₁, hg₁, hgaps₁, heq⟩ := ih fun x hx ↦ hgs x (List.mem_cons_of_mem s hx)
    refine ⟨s, PiNat.prependWord [g₁] gaps₁, hgs s List.mem_cons_self, fun k ↦ ?_, ?_⟩
    · cases k with
      | zero => rw [PiNat.prependWord_apply_of_lt (by simp)]; exact hg₁
      | succ k =>
        rw [Nat.add_comm, ← List.length_singleton (a := g₁), PiNat.prependWord_apply_length_add]
        exact hgaps₁ k
    · rw [sGapCoreWord_cons, PiNat.prependWord_append, heq, sGapBlock_def,
        prependWord_block_sGapSeq]
/-- When `S` is nonempty, every core word in `sGapCoreLang S` belongs to the prefix language of
`sGapSubshift S`. -/
theorem sGapCoreLang_subset_prefixLanguage {S : Set ℕ} (hS : S.Nonempty) :
    sGapCoreLang S ⊆ prefixLanguage (sGapSubshift S : Set (ℕ → Bool)) := by
  rcases hS with ⟨s₀, hs₀⟩; rintro w ⟨gs, hgs, rfl⟩
  obtain ⟨g₁, gaps₁, hg₁, hgaps₁, heq⟩ :=
    exists_sGapSeq_of_sGapCoreWord gs hgs hs₀ (fun _ ↦ hs₀)
  refine mem_prefixLanguage_sGapSubshift_iff.mpr ⟨sGapSeq g₁ gaps₁,
    ⟨g₁, gaps₁, hgaps₁, fun hfin ↦ le_csSup hfin.bddAbove hg₁, rfl⟩, ?_⟩
  rw [← heq, prefixWord_prependWord]
/-- The finite set $\mathcal{G}_n(S)$ of core words in `sGapCoreLang S` of length `n`. -/
def sGapCoreFinset (S : Set ℕ) (n : ℕ) : Finset (List Bool) := by
  classical exact (Dynamics.wordsOfLengthFinset Bool n).filter fun w ↦ w ∈ sGapCoreLang S
/-- Definitional expansion of `sGapCoreFinset`. -/
theorem sGapCoreFinset_def (S : Set ℕ) (n : ℕ) : sGapCoreFinset S n = by
    classical exact (Dynamics.wordsOfLengthFinset Bool n).filter fun w ↦ w ∈ sGapCoreLang S := rfl
/-- Membership characterization for `sGapCoreFinset S n`. -/
@[simp, grind =] theorem mem_sGapCoreFinset_iff {S : Set ℕ} {n : ℕ} {w : List Bool} :
    w ∈ sGapCoreFinset S n ↔ w.length = n ∧ w ∈ sGapCoreLang S := by
  classical
  change w ∈ (Dynamics.wordsOfLengthFinset Bool n).filter _ ↔ _
  rw [Finset.mem_filter, Dynamics.mem_wordsOfLengthFinset_iff]
/-- At length `0`, `sGapCoreFinset S 0` is always `{[]}`. -/
@[simp] theorem sGapCoreFinset_zero (S : Set ℕ) : sGapCoreFinset S 0 = {[]} := by
  ext w; rw [mem_sGapCoreFinset_iff, Finset.mem_singleton, List.length_eq_zero_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ nil_mem_sGapCoreLang S⟩⟩
/-- When `S` is nonempty, `sGapCoreFinset S n ⊆ sGapLangFinset S n` for every `n : ℕ`. -/
theorem sGapCoreFinset_subset_sGapLangFinset {S : Set ℕ} (hS : S.Nonempty) (n : ℕ) :
    sGapCoreFinset S n ⊆ sGapLangFinset S n := fun _ hw ↦ by
  rcases mem_sGapCoreFinset_iff.mp hw with ⟨hlen, hcore⟩
  exact mem_sGapLangFinset_iff.mpr ⟨hlen, sGapCoreLang_subset_prefixLanguage hS hcore⟩
/-- Iterated concatenation of `k` core words of length `n` lies in `sGapCoreFinset S (k * n)`. -/
theorem flatten_ofFn_mem_sGapCoreFinset {S : Set ℕ} {n k : ℕ} {ws : Fin k → List Bool}
    (hws : ∀ i, ws i ∈ sGapCoreFinset S n) :
    (List.ofFn ws).flatten ∈ sGapCoreFinset S (k * n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.flatten_cons, Nat.succ_mul, Nat.add_comm]
    have h0 := mem_sGapCoreFinset_iff.mp (hws 0)
    have hrest := mem_sGapCoreFinset_iff.mp (ih fun i ↦ hws i.succ)
    exact mem_sGapCoreFinset_iff.mpr
      ⟨by rw [List.length_append, h0.1, hrest.1], append_mem_sGapCoreLang h0.2 hrest.2⟩
/-- Iterated concatenation $(\mathcal{G}_n)^k \subseteq \mathcal{L}_{kn}$: when `S` is nonempty and
every `ws i ∈ sGapCoreFinset S n`, `(List.ofFn ws).flatten ∈ sGapLangFinset S (k * n)`. -/
theorem flatten_ofFn_mem_sGapLangFinset {S : Set ℕ} (hS : S.Nonempty) {n k : ℕ}
    {ws : Fin k → List Bool} (hws : ∀ i, ws i ∈ sGapCoreFinset S n) :
    (List.ofFn ws).flatten ∈ sGapLangFinset S (k * n) :=
  sGapCoreFinset_subset_sGapLangFinset hS (k * n) (flatten_ofFn_mem_sGapCoreFinset hws)
/-- Flattening `k`-tuples of words of equal length `n` is injective. -/
theorem eq_of_flatten_ofFn_eq {A : Type*} {n k : ℕ} {ws₁ ws₂ : Fin k → List A}
    (h₁ : ∀ i, (ws₁ i).length = n) (h₂ : ∀ i, (ws₂ i).length = n)
    (heq : (List.ofFn ws₁).flatten = (List.ofFn ws₂).flatten) : ws₁ = ws₂ := by
  induction k with
  | zero => exact funext fun i ↦ Fin.elim0 i
  | succ k ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons, List.flatten_cons] at heq
    obtain ⟨h0, htail⟩ := List.append_inj heq ((h₁ 0).trans (h₂ 0).symm)
    have hsucc := ih (fun i ↦ h₁ i.succ) (fun i ↦ h₂ i.succ) htail
    exact funext fun i ↦ Fin.cases h0 (fun j ↦ congrFun hsucc j) i
/-- `ws ↦ (List.ofFn ws).flatten` is injective on `k`-tuples of words in `sGapCoreFinset S n`. -/
theorem injective_flatten_ofFn_sGapCoreFinset (S : Set ℕ) (n k : ℕ) :
    Injective (fun ws : {ws : Fin k → List Bool // ∀ i, ws i ∈ sGapCoreFinset S n} ↦
      (List.ofFn ws.1).flatten) := fun ws₁ ws₂ heq ↦
  Subtype.ext <| eq_of_flatten_ofFn_eq
    (fun i ↦ (mem_sGapCoreFinset_iff.mp (ws₁.2 i)).1)
    (fun i ↦ (mem_sGapCoreFinset_iff.mp (ws₂.2 i)).1) heq
/-- The Climenhaga--Thompson prefix language $\mathcal{C}^p(S)$: the empty word together with
blocks $0^m 1$ for $m \notin S$ (and $m \le \sup S$ when $S$ is finite). -/
def sGapPrefixLang (S : Set ℕ) : Set (List Bool) :=
  {[]} ∪ {w | ∃ m : ℕ, m ∉ S ∧ (S.Finite → m ≤ sSup S) ∧ w = List.replicate m false ++ [true]}
/-- Definitional expansion of `sGapPrefixLang`. -/
theorem sGapPrefixLang_def (S : Set ℕ) : sGapPrefixLang S = {[]} ∪
    {w | ∃ m : ℕ, m ∉ S ∧ (S.Finite → m ≤ sSup S) ∧ w = List.replicate m false ++ [true]} := rfl
/-- Membership characterization for `sGapPrefixLang S`. -/
@[simp, grind =] theorem mem_sGapPrefixLang_iff {S : Set ℕ} {w : List Bool} :
    w ∈ sGapPrefixLang S ↔ w = [] ∨
      ∃ m : ℕ, m ∉ S ∧ (S.Finite → m ≤ sSup S) ∧ w = List.replicate m false ++ [true] := by
  rw [sGapPrefixLang_def, mem_union, mem_singleton_iff, Set.mem_ofPred_eq]
/-- The finite set $\mathcal{C}^p_n(S)$ of prefix words in `sGapPrefixLang S` of length `n`. -/
def sGapPrefixFinset (S : Set ℕ) (n : ℕ) : Finset (List Bool) := by
  classical exact (Dynamics.wordsOfLengthFinset Bool n).filter fun w ↦ w ∈ sGapPrefixLang S
/-- Definitional expansion of `sGapPrefixFinset`. -/
theorem sGapPrefixFinset_def (S : Set ℕ) (n : ℕ) : sGapPrefixFinset S n = by
    classical exact (Dynamics.wordsOfLengthFinset Bool n).filter fun w ↦ w ∈ sGapPrefixLang S := rfl
/-- Membership characterization for `sGapPrefixFinset S n`. -/
@[simp, grind =] theorem mem_sGapPrefixFinset_iff {S : Set ℕ} {n : ℕ} {w : List Bool} :
    w ∈ sGapPrefixFinset S n ↔ w.length = n ∧ w ∈ sGapPrefixLang S := by
  classical
  change w ∈ (Dynamics.wordsOfLengthFinset Bool n).filter _ ↔ _
  rw [Finset.mem_filter, Dynamics.mem_wordsOfLengthFinset_iff]
/-- At length `0`, `sGapPrefixFinset S 0` equals `{[]}`. -/
@[simp] theorem sGapPrefixFinset_zero (S : Set ℕ) : sGapPrefixFinset S 0 = {[]} := by
  ext w; rw [mem_sGapPrefixFinset_iff, Finset.mem_singleton, List.length_eq_zero_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, mem_sGapPrefixLang_iff.mpr (.inl h)⟩⟩
/-- For `1 ≤ n`, `sGapPrefixFinset S n` is contained in `{0^{n - 1} 1}`. -/
theorem sGapPrefixFinset_subset_singleton {S : Set ℕ} {n : ℕ} (hn : 1 ≤ n) :
    sGapPrefixFinset S n ⊆ {List.replicate (n - 1) false ++ [true]} := by
  intro w hw
  rcases mem_sGapPrefixFinset_iff.mp hw with ⟨hlen, hpre⟩
  rcases mem_sGapPrefixLang_iff.mp hpre with rfl | ⟨m, _, _, rfl⟩
  · simp at hlen; omega
  · simp only [List.length_append, List.length_replicate, List.length_singleton] at hlen
    rw [Finset.mem_singleton, show m = n - 1 by omega]
/-- `sGapPrefixFinset S n` has cardinality at most `1` for every `n : ℕ`. -/
theorem card_sGapPrefixFinset_le_one (S : Set ℕ) (n : ℕ) : (sGapPrefixFinset S n).card ≤ 1 := by
  cases n with
  | zero => simp
  | succ m =>
    exact (Finset.card_le_card (sGapPrefixFinset_subset_singleton (Nat.succ_pos m))).trans_eq
      (Finset.card_singleton _)
/-- The Climenhaga--Thompson suffix language $\mathcal{C}^s(S)$: pure-zero words $0^m$ (with
$m \le \sup S$ when $S$ is finite). -/
def sGapSuffixLang (S : Set ℕ) : Set (List Bool) :=
  {w | ∃ m : ℕ, (S.Finite → m ≤ sSup S) ∧ w = List.replicate m false}
/-- Definitional expansion of `sGapSuffixLang`. -/
theorem sGapSuffixLang_def (S : Set ℕ) :
    sGapSuffixLang S = {w | ∃ m : ℕ, (S.Finite → m ≤ sSup S) ∧ w = List.replicate m false} := rfl
/-- Membership characterization for `sGapSuffixLang S`. -/
@[simp, grind =] theorem mem_sGapSuffixLang_iff {S : Set ℕ} {w : List Bool} :
    w ∈ sGapSuffixLang S ↔ ∃ m : ℕ, (S.Finite → m ≤ sSup S) ∧ w = List.replicate m false :=
  Iff.rfl
/-- The empty word belongs to `sGapSuffixLang S`. -/
theorem nil_mem_sGapSuffixLang (S : Set ℕ) : [] ∈ sGapSuffixLang S :=
  ⟨0, fun _ ↦ Nat.zero_le _, rfl⟩
/-- The finite set $\mathcal{C}^s_n(S)$ of suffix words in `sGapSuffixLang S` of length `n`. -/
def sGapSuffixFinset (S : Set ℕ) (n : ℕ) : Finset (List Bool) := by
  classical exact (Dynamics.wordsOfLengthFinset Bool n).filter fun w ↦ w ∈ sGapSuffixLang S
/-- Definitional expansion of `sGapSuffixFinset`. -/
theorem sGapSuffixFinset_def (S : Set ℕ) (n : ℕ) : sGapSuffixFinset S n = by
    classical exact (Dynamics.wordsOfLengthFinset Bool n).filter fun w ↦ w ∈ sGapSuffixLang S := rfl
/-- Membership characterization for `sGapSuffixFinset S n`. -/
@[simp, grind =] theorem mem_sGapSuffixFinset_iff {S : Set ℕ} {n : ℕ} {w : List Bool} :
    w ∈ sGapSuffixFinset S n ↔ w.length = n ∧ w ∈ sGapSuffixLang S := by
  classical
  change w ∈ (Dynamics.wordsOfLengthFinset Bool n).filter _ ↔ _
  rw [Finset.mem_filter, Dynamics.mem_wordsOfLengthFinset_iff]
/-- At length `0`, `sGapSuffixFinset S 0` equals `{[]}`. -/
@[simp] theorem sGapSuffixFinset_zero (S : Set ℕ) : sGapSuffixFinset S 0 = {[]} := by
  ext w; rw [mem_sGapSuffixFinset_iff, Finset.mem_singleton, List.length_eq_zero_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ nil_mem_sGapSuffixLang S⟩⟩
/-- For every `n : ℕ`, `sGapSuffixFinset S n` is contained in `{0^n}`. -/
theorem sGapSuffixFinset_subset_singleton (S : Set ℕ) (n : ℕ) :
    sGapSuffixFinset S n ⊆ {List.replicate n false} := by
  intro w hw; rcases mem_sGapSuffixFinset_iff.mp hw with ⟨hlen, m, _, rfl⟩
  rw [List.length_replicate] at hlen; rw [Finset.mem_singleton, hlen]
/-- When `S.Finite → n ≤ sSup S`, `sGapSuffixFinset S n` equals `{0^n}`. -/
theorem sGapSuffixFinset_eq_singleton {S : Set ℕ} {n : ℕ} (h : S.Finite → n ≤ sSup S) :
    sGapSuffixFinset S n = {List.replicate n false} :=
  Finset.Subset.antisymm (sGapSuffixFinset_subset_singleton S n) <|
    Finset.singleton_subset_iff.mpr <|
      mem_sGapSuffixFinset_iff.mpr ⟨List.length_replicate, n, h, rfl⟩
/-- `sGapSuffixFinset S n` has cardinality at most `1` for every `n : ℕ`. -/
theorem card_sGapSuffixFinset_le_one (S : Set ℕ) (n : ℕ) : (sGapSuffixFinset S n).card ≤ 1 :=
  (Finset.card_le_card (sGapSuffixFinset_subset_singleton S n)).trans_eq (Finset.card_singleton _)
private theorem prefixWord_sGapSeq_le_eq_replicate {n L : ℕ} (hL : L ≤ n) (gaps : ℕ → ℕ) :
    prefixWord (sGapSeq n gaps) L = List.replicate L false := by
  have hsplit : n = L + (n - L) := (Nat.add_sub_of_le hL).symm
  rw [sGapSeq_eq_prependWord_replicate]; nth_rw 1 [hsplit]
  rw [List.replicate_add, PiNat.prependWord_append]
  have h := prefixWord_prependWord (List.replicate L false)
    (PiNat.prependWord (List.replicate (n - L) false) (sGapSeq 0 gaps))
  rwa [List.length_replicate] at h
private theorem prefixWord_sGapSeq_core_suffix {S : Set ℕ} (R : ℕ) :
    ∀ (gaps : ℕ → ℕ), (∀ k, gaps k ∈ S) →
      ∃ v ∈ sGapCoreLang S, ∃ z ∈ sGapSuffixLang S,
        prefixWord (sGapSeq (gaps 0) (fun k ↦ gaps (k + 1))) R = v ++ z := by
  refine Nat.strong_induction_on R fun R ih gaps hgaps ↦ ?_
  rcases le_or_gt R (gaps 0) with hle | hgt
  · refine ⟨[], nil_mem_sGapCoreLang S, List.replicate R false,
      ⟨R, fun hfin ↦ hle.trans (le_csSup hfin.bddAbove (hgaps 0)), rfl⟩, ?_⟩
    rw [List.nil_append, prefixWord_sGapSeq_le_eq_replicate hle]
  · let R' : ℕ := R - (gaps 0 + 1)
    have hR_eq : R = (gaps 0 + 1) + R' := (Nat.add_sub_of_le (Nat.succ_le_of_lt hgt)).symm
    obtain ⟨v', hv', z, hz, heq'⟩ := ih R' (by omega) (fun k ↦ gaps (k + 1)) (fun k ↦ hgaps (k + 1))
    refine ⟨sGapBlock (gaps 0) ++ v',
      append_mem_sGapCoreLang (sGapBlock_mem_sGapCoreLang (hgaps 0)) hv', z, hz, ?_⟩
    rw [hR_eq, sGapSeq_eq_prependWord_block (gaps 0) (fun k ↦ gaps (k + 1)), prefixWord_add]
    have hlen : (List.replicate (gaps 0) false ++ [true]).length = gaps 0 + 1 := by simp
    rw [← hlen, prefixWord_prependWord, shift_length_prependWord, heq', ← sGapBlock_def,
      List.append_assoc]
private theorem exists_mem_ge_of_finite_le_sSup {S : Set ℕ} (hS : S.Nonempty) {m : ℕ}
    (hm : S.Finite → m ≤ sSup S) : ∃ s ∈ S, m ≤ s := by
  by_cases hfin : S.Finite
  · exact ⟨sSup S, Nat.sSup_mem hS hfin.bddAbove, hm hfin⟩
  · have hinf : S.Infinite := hfin
    have hnb : ¬ BddAbove S := fun ⟨b, hb⟩ ↦ hinf ((Set.finite_le_nat b).subset hb)
    obtain ⟨s, hs, hms⟩ := not_bddAbove_iff.mp hnb m
    exact ⟨s, hs, hms.le⟩
/-- **Climenhaga--Thompson language decomposition** $\mathcal{L}(X_S) = \mathcal{C}^p \mathcal{G}
\mathcal{C}^s$: for any nonempty set $S \subseteq \mathbb{N}$, a finite word belongs to
`prefixLanguage (sGapSubshift S)` if and only if it decomposes as `u ++ v ++ z` with
`u ∈ sGapPrefixLang S`, `v ∈ sGapCoreLang S`, and `z ∈ sGapSuffixLang S`. -/
theorem prefixLanguage_sGapSubshift_eq_decomp {S : Set ℕ} (hS : S.Nonempty) {w : List Bool} :
    w ∈ prefixLanguage (sGapSubshift S : Set (ℕ → Bool)) ↔
      ∃ u ∈ sGapPrefixLang S, ∃ v ∈ sGapCoreLang S, ∃ z ∈ sGapSuffixLang S,
        w = u ++ v ++ z := by
  rw [mem_prefixLanguage_sGapSubshift_iff]
  refine ⟨fun ⟨_, ⟨n, gaps, hgaps, hn, rfl⟩, hpre⟩ ↦ ?_,
    fun ⟨u, hu, v, hv, z, hz, hw⟩ ↦ ?_⟩
  · rcases le_or_gt w.length n with hle | hgt
    · rw [prefixWord_sGapSeq_le_eq_replicate hle] at hpre
      exact ⟨[], mem_sGapPrefixLang_iff.mpr (.inl rfl), [], nil_mem_sGapCoreLang S,
        List.replicate w.length false, ⟨w.length, fun hfin ↦ hle.trans (hn hfin), rfl⟩,
        by rw [List.nil_append, List.nil_append, hpre]⟩
    · let R : ℕ := w.length - (n + 1)
      have hlen_eq : w.length = (n + 1) + R := (Nat.add_sub_of_le (Nat.succ_le_of_lt hgt)).symm
      rw [hlen_eq, sGapSeq_eq_prependWord_block n gaps, prefixWord_add] at hpre
      have hblen : (List.replicate n false ++ [true]).length = n + 1 := by simp
      rw [← hblen, prefixWord_prependWord, shift_length_prependWord] at hpre
      obtain ⟨v', hv', z, hz, hvz⟩ := prefixWord_sGapSeq_core_suffix R gaps hgaps
      rw [hvz] at hpre
      by_cases hnS : n ∈ S
      · refine ⟨[], mem_sGapPrefixLang_iff.mpr (.inl rfl), sGapBlock n ++ v',
          append_mem_sGapCoreLang (sGapBlock_mem_sGapCoreLang hnS) hv', z, hz, ?_⟩
        rw [← hpre]; simp only [sGapBlock_def, List.nil_append, List.append_assoc]
      · refine ⟨List.replicate n false ++ [true],
          mem_sGapPrefixLang_iff.mpr (.inr ⟨n, hnS, hn, rfl⟩), v', hv', z, hz, ?_⟩
        rw [← hpre]; simp only [List.append_assoc]
  · subst hw
    rcases mem_sGapSuffixLang_iff.mp hz with ⟨mz, hmz, rfl⟩
    obtain ⟨s₀, hs₀, hmz_le⟩ := exists_mem_ge_of_finite_le_sSup hS hmz
    rcases mem_sGapCoreLang_iff.mp hv with ⟨gs, hgs, rfl⟩
    obtain ⟨g₁, gaps₁, hg₁, hgaps₁, hcore_seq⟩ :=
      exists_sGapSeq_of_sGapCoreWord gs hgs hs₀ (fun _ ↦ hs₀)
    have htail : sGapSeq s₀ (fun _ ↦ s₀) =
        PiNat.prependWord (List.replicate mz false)
          (PiNat.prependWord (List.replicate (s₀ - mz) false) (sGapSeq 0 (fun _ ↦ s₀))) := by
      have hs₀_eq : s₀ = mz + (s₀ - mz) := (Nat.add_sub_of_le hmz_le).symm
      rw [sGapSeq_eq_prependWord_replicate s₀ (fun _ ↦ s₀)]; nth_rw 1 [hs₀_eq]
      rw [List.replicate_add, PiNat.prependWord_append]
    rcases mem_sGapPrefixLang_iff.mp hu with rfl | ⟨mu, _, hmu_fin, rfl⟩
    · refine ⟨sGapSeq g₁ gaps₁, ⟨g₁, gaps₁, hgaps₁, fun hfin ↦ le_csSup hfin.bddAbove hg₁, rfl⟩,
        ?_⟩
      rw [List.nil_append, ← hcore_seq, htail, ← PiNat.prependWord_append, prefixWord_prependWord]
    · refine ⟨sGapSeq mu (PiNat.prependWord [g₁] gaps₁),
        ⟨mu, PiNat.prependWord [g₁] gaps₁, fun k ↦ ?_, hmu_fin, rfl⟩, ?_⟩
      · cases k with
        | zero => rw [PiNat.prependWord_apply_of_lt (by simp)]; exact hg₁
        | succ k =>
          rw [Nat.add_comm, ← List.length_singleton (a := g₁), PiNat.prependWord_apply_length_add]
          exact hgaps₁ k
      · rw [← prependWord_block_sGapSeq, ← hcore_seq, htail, ← PiNat.prependWord_append,
          ← PiNat.prependWord_append, List.append_assoc, prefixWord_prependWord]
/-- **Length-$n$ Climenhaga--Thompson covering**: every word `w ∈ sGapLangFinset S n` decomposes as
`w = u ++ v ++ z` with `u ∈ sGapPrefixFinset S i`, `v ∈ sGapCoreFinset S j`,
`z ∈ sGapSuffixFinset S k`, and `i + j + k = n`. -/
theorem exists_decomp_of_mem_sGapLangFinset {S : Set ℕ} {n : ℕ} {w : List Bool}
    (hw : w ∈ sGapLangFinset S n) :
    ∃ i j k : ℕ, i + j + k = n ∧
      ∃ u ∈ sGapPrefixFinset S i, ∃ v ∈ sGapCoreFinset S j, ∃ z ∈ sGapSuffixFinset S k,
        w = u ++ v ++ z := by
  rcases mem_sGapLangFinset_iff.mp hw with ⟨hlen, hwL⟩
  obtain ⟨_, ⟨_, gaps, hgaps, _, _⟩, _⟩ := mem_prefixLanguage_sGapSubshift_iff.mp hwL
  have hS : S.Nonempty := ⟨gaps 0, hgaps 0⟩
  obtain ⟨u, hu, v, hv, z, hz, rfl⟩ := (prefixLanguage_sGapSubshift_eq_decomp hS).mp hwL
  refine ⟨u.length, v.length, z.length, ?_, u, mem_sGapPrefixFinset_iff.mpr ⟨rfl, hu⟩,
    v, mem_sGapCoreFinset_iff.mpr ⟨rfl, hv⟩, z, mem_sGapSuffixFinset_iff.mpr ⟨rfl, hz⟩, rfl⟩
  rw [← hlen]; simp only [List.length_append]
/-- Nonnegative multiplicative sum bound across the length-$n$ Climenhaga--Thompson decomposition:
for any `f : List Bool → ℝ` with `0 ≤ f w` and `f (u ++ v) = f u * f v`,
$\sum_{w \in \mathcal{L}_n(X_S)} f(w) \le \sum_{m=0}^n \sum_{i=0}^m
(\sum_{u \in \mathcal{C}^p_i} f(u)) (\sum_{v \in \mathcal{G}_{n-m}} f(v))
(\sum_{z \in \mathcal{C}^s_{m-i}} f(z))$. -/
theorem sum_sGapLangFinset_le_decomp {S : Set ℕ} (n : ℕ) {f : List Bool → ℝ}
    (hf_nonneg : ∀ w, 0 ≤ f w) (hf_append : ∀ u v, f (u ++ v) = f u * f v) :
    ∑ w ∈ sGapLangFinset S n, f w ≤
      ∑ m ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (m + 1),
        (∑ u ∈ sGapPrefixFinset S i, f u) *
          (∑ v ∈ sGapCoreFinset S (n - m), f v) *
          (∑ z ∈ sGapSuffixFinset S (m - i), f z) := by
  classical
  let allT := (Finset.range (n + 1)).sigma fun m ↦ (Finset.range (m + 1)).sigma fun i ↦
    sGapPrefixFinset S i ×ˢ (sGapCoreFinset S (n - m) ×ˢ sGapSuffixFinset S (m - i))
  let cmap : (Σ _ : ℕ, Σ _ : ℕ, List Bool × List Bool × List Bool) → List Bool :=
    fun t ↦ t.2.2.1 ++ t.2.2.2.1 ++ t.2.2.2.2
  have hsub : sGapLangFinset S n ⊆ allT.image cmap := by
    intro w hw
    obtain ⟨i, j, k, hijk, u, hu, v, hv, z, hz, rfl⟩ := exists_decomp_of_mem_sGapLangFinset hw
    refine Finset.mem_image.mpr ⟨⟨i + k, ⟨i, (u, v, z)⟩⟩,
      Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
        Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
          Finset.mem_product.mpr ⟨hu, Finset.mem_product.mpr ⟨?_, ?_⟩⟩⟩⟩, rfl⟩
    · dsimp only; rwa [show n - (i + k) = j by omega]
    · dsimp only; rwa [show i + k - i = k by omega]
  calc
    ∑ w ∈ sGapLangFinset S n, f w ≤ ∑ w ∈ allT.image cmap, f w :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hf_nonneg _
    _ ≤ ∑ t ∈ allT, f (cmap t) := Finset.sum_image_le_of_nonneg fun _ _ ↦ hf_nonneg _
    _ = ∑ m ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (m + 1),
          (∑ u ∈ sGapPrefixFinset S i, f u) *
            (∑ v ∈ sGapCoreFinset S (n - m), f v) *
            (∑ z ∈ sGapSuffixFinset S (m - i), f z) := by
      rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [cmap, hf_append, mul_assoc]; rw [Finset.sum_product]
      have h1 : ∀ u : List Bool,
          ∑ q ∈ sGapCoreFinset S (n - m) ×ˢ sGapSuffixFinset S (m - i), f u * (f q.1 * f q.2) =
            f u * ((∑ v ∈ sGapCoreFinset S (n - m), f v) *
              (∑ z ∈ sGapSuffixFinset S (m - i), f z)) := fun u ↦ by
        rw [← Finset.mul_sum, Finset.sum_product]; congr 1
        simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]
      simp_rw [h1, ← Finset.sum_mul]
end ClimenhagaThompson

/-! ### 4. Singleton vs nontrivial $S$, golden-mean shift, and prime-gap shift -/

section SingletonAndNontrivial
/-- For a singleton gap set `S = {s₀}`, the word complexity of `sGapSubshift {s₀}` is bounded above
by `s₀ + 1` for every length `n : ℕ` (the cyclic shifts of $(0^{s_0} 1)^\infty$). -/
theorem card_sGapLangFinset_singleton_le (s₀ n : ℕ) :
    (sGapLangFinset {s₀} n).card ≤ s₀ + 1 := by
  classical
  have hsub : sGapLangFinset {s₀} n ⊆
      (Finset.range (s₀ + 1)).image fun m ↦ prefixWord (sGapSeq m (fun _ ↦ s₀)) n := by
    intro w hw; rcases mem_sGapLangFinset_iff.mp hw with ⟨hlen, hwL⟩
    obtain ⟨_, ⟨m, gaps, hgaps, hm, rfl⟩, hpre⟩ := mem_prefixLanguage_sGapSubshift_iff.mp hwL
    have hgaps_eq : gaps = fun _ ↦ s₀ := funext fun k ↦ mem_singleton_iff.mp (hgaps k)
    have hm_le : m ≤ s₀ := by simpa using hm (Set.finite_singleton s₀)
    rw [hgaps_eq, hlen] at hpre
    exact Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le hm_le), hpre⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (Finset.card_range _))
/-- Two distinct gap lengths `s₁ ≠ s₂` yield distinct equal-length two-block core words
`sGapBlock s₁ ++ sGapBlock s₂ ≠ sGapBlock s₂ ++ sGapBlock s₁`. -/
theorem sGapBlock_append_ne_comm {s₁ s₂ : ℕ} (hne : s₁ ≠ s₂) :
    sGapBlock s₁ ++ sGapBlock s₂ ≠ sGapBlock s₂ ++ sGapBlock s₁ := fun heq ↦
  hne (sGapBlock_append_inj.mp heq).1
/-- Whenever `s₁ ∈ S`, `s₂ ∈ S`, and `s₁ ≠ s₂`, `sGapCoreFinset S (s₁ + s₂ + 2)` contains at least
two distinct words (`sGapBlock s₁ ++ sGapBlock s₂` and `sGapBlock s₂ ++ sGapBlock s₁`). -/
theorem two_le_card_sGapCoreFinset_of_ne {S : Set ℕ} {s₁ s₂ : ℕ} (hs₁ : s₁ ∈ S) (hs₂ : s₂ ∈ S)
    (hne : s₁ ≠ s₂) : 2 ≤ (sGapCoreFinset S (s₁ + s₂ + 2)).card := by
  refine Finset.one_lt_card_iff.mpr
    ⟨sGapBlock s₁ ++ sGapBlock s₂, sGapBlock s₂ ++ sGapBlock s₁, ?_, ?_,
      sGapBlock_append_ne_comm hne⟩
  · exact mem_sGapCoreFinset_iff.mpr ⟨by simp; omega,
      append_mem_sGapCoreLang (sGapBlock_mem_sGapCoreLang hs₁) (sGapBlock_mem_sGapCoreLang hs₂)⟩
  · exact mem_sGapCoreFinset_iff.mpr ⟨by simp; omega,
      append_mem_sGapCoreLang (sGapBlock_mem_sGapCoreLang hs₂) (sGapBlock_mem_sGapCoreLang hs₁)⟩
/-- Whenever `S` has at least two distinct elements (`S.Nontrivial`), there exists a positive block
length `L ≥ 1` at which `sGapCoreFinset S L` has cardinality at least `2`. -/
theorem two_le_card_sGapCoreFinset_of_nontrivial {S : Set ℕ} (hS : S.Nontrivial) :
    ∃ L : ℕ, 1 ≤ L ∧ 2 ≤ (sGapCoreFinset S L).card := by
  obtain ⟨s₁, hs₁, s₂, hs₂, hne⟩ := hS
  exact ⟨s₁ + s₂ + 2, by omega, two_le_card_sGapCoreFinset_of_ne hs₁ hs₂ hne⟩
end SingletonAndNontrivial

section GoldenMeanAndPrimeGap
private theorem sGapPos_add_two_le {n : ℕ} {gaps : ℕ → ℕ} (hgaps : ∀ k, 1 ≤ gaps k) :
    ∀ {k₁ k₂ : ℕ}, k₁ < k₂ →
      n + k₁ + (∑ j ∈ Finset.range k₁, gaps j) + 2 ≤
        n + k₂ + ∑ j ∈ Finset.range k₂, gaps j := by
  intro k₁ k₂ hlt
  induction k₂, Nat.succ_le_of_lt hlt using Nat.le_induction with
  | base => rw [Finset.sum_range_succ]; have := hgaps k₁; omega
  | succ m _ ih => rw [Finset.sum_range_succ]; omega
private theorem split_first_true :
    ∀ w : List Bool, (∀ b ∈ w, b = false) ∨
      ∃ (s : ℕ) (rest : List Bool), w = List.replicate s false ++ true :: rest
  | [] => .inl (by simp)
  | true :: rest => .inr ⟨0, rest, rfl⟩
  | false :: u =>
    match split_first_true u with
    | .inl hu => .inl fun b hb ↦ (List.mem_cons.mp hb).elim id (hu b)
    | .inr ⟨s, rest, hu⟩ => .inr ⟨s + 1, rest, by rw [List.replicate_succ, List.cons_append, hu]⟩
private theorem goldenMeanWord_mem_core_append_suffix (hinf : ¬ ({s : ℕ | 1 ≤ s} : Set ℕ).Finite)
    (m : ℕ) :
    ∀ w : List Bool, w.length = m → (∀ u v, w ≠ u ++ true :: true :: v) →
      (∀ rest, w ≠ true :: rest) →
      ∃ v ∈ sGapCoreLang {s : ℕ | 1 ≤ s}, ∃ z ∈ sGapSuffixLang {s : ℕ | 1 ≤ s}, w = v ++ z := by
  refine Nat.strong_induction_on m fun m ih w hlen hno hnot_true ↦ ?_
  rcases split_first_true w with hall | ⟨s, rest, rfl⟩
  · exact ⟨[], nil_mem_sGapCoreLang _, List.replicate w.length false,
      ⟨w.length, fun hf ↦ (hinf hf).elim, rfl⟩,
      (List.nil_append _).symm ▸ List.eq_replicate_iff.mpr ⟨rfl, hall⟩⟩
  · have hs_pos : 1 ≤ s := by
      rcases Nat.eq_zero_or_pos s with rfl | hpos
      · exact False.elim (hnot_true rest rfl)
      · exact hpos
    have hrest_no : ∀ u v, rest ≠ u ++ true :: true :: v := fun u v h ↦
      hno (List.replicate s false ++ [true] ++ u) v (by simp [h, List.append_assoc])
    have hrest_head : ∀ tail, rest ≠ true :: tail := fun tail h ↦
      hno (List.replicate s false) tail (by simp [h])
    have hrest_lt : rest.length < m := by rw [← hlen]; simp; omega
    obtain ⟨v', hv', z, hz, hrest_eq⟩ := ih rest.length hrest_lt rest rfl hrest_no hrest_head
    refine ⟨sGapBlock s ++ v',
      append_mem_sGapCoreLang (sGapBlock_mem_sGapCoreLang hs_pos) hv', z, hz, ?_⟩
    rw [hrest_eq, sGapBlock_def]; simp only [List.append_assoc, List.cons_append, List.nil_append]
/-- **Golden-mean shift as an $S$-gap shift**: the $S$-gap shift `sGapSubshift {s : ℕ | 1 ≤ s}`
equals `SymbolicDynamics.FullShift.goldenMeanSubshift` (forbidden word `11`). -/
theorem sGapSubshift_posNat_eq_goldenMeanSubshift :
    sGapSubshift {s : ℕ | 1 ≤ s} = goldenMeanSubshift := by
  let S₁ : Set ℕ := {s : ℕ | 1 ≤ s}
  have hS₁ : S₁.Nonempty := ⟨1, show (1 : ℕ) ≤ 1 from le_rfl⟩
  have hinf : ¬ S₁.Finite :=
    Set.infinite_coe_iff.mp (Infinite.of_injective (fun k : ℕ ↦ (⟨k + 1, by simp [S₁]⟩ : S₁))
      fun _ _ h ↦ by simpa using Subtype.ext_iff.mp h)
  apply le_antisymm
  · refine closure_minimal ?_ goldenMeanSubshift.isClosed
    rintro _ ⟨n, gaps, hgaps, _, rfl⟩
    rw [SetLike.mem_coe, mem_goldenMeanSubshift_iff]
    rintro i ⟨hi0, hi1⟩
    rcases sGapSeq_eq_true_iff.mp hi0 with ⟨k₁, hk₁⟩
    rcases sGapSeq_eq_true_iff.mp hi1 with ⟨k₂, hk₂⟩
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · have := sGapPos_add_two_le (n := n) hgaps hlt; omega
    · omega
    · have := sGapPos_add_two_le (n := n) hgaps hgt; omega
  · intro x hx
    refine mem_of_isClosed_of_forall_prefixWord_mem (sGapSubshift S₁).isClosed fun m ↦ ?_
    change prefixWord x m ∈ prefixLanguage (sGapSubshift S₁ : Set (ℕ → Bool))
    rw [prefixLanguage_sGapSubshift_eq_decomp hS₁]
    have hno : ∀ u v, prefixWord x m ≠ u ++ true :: true :: v := fun u v heq ↦ by
      have hi1 : u.length + 1 < (prefixWord x m).length := by simp [heq]
      have hx0 : x u.length = true := by
        rw [← getElem_prefixWord x m u.length (by omega)]
        have h := congrArg (fun w : List Bool ↦ w[u.length]?) heq
        simpa [List.getElem?_eq_getElem (by omega : u.length < (prefixWord x m).length)] using h
      have hx1 : x (u.length + 1) = true := by
        rw [← getElem_prefixWord x m (u.length + 1) hi1]
        have h := congrArg (fun w : List Bool ↦ w[u.length + 1]?) heq
        rw [List.getElem?_eq_getElem hi1, List.getElem?_append_right (by omega),
          show u.length + 1 - u.length = 1 by omega] at h
        exact Option.some.inj h
      exact mem_goldenMeanSubshift_iff.mp hx u.length ⟨hx0, hx1⟩
    cases hw : prefixWord x m with
    | nil =>
      exact ⟨[], mem_sGapPrefixLang_iff.mpr (.inl rfl), [], nil_mem_sGapCoreLang S₁,
        [], nil_mem_sGapSuffixLang S₁, by simp⟩
    | cons b rest =>
      cases b
      · obtain ⟨v, hv, z, hz, heq⟩ :=
          goldenMeanWord_mem_core_append_suffix hinf (false :: rest).length (false :: rest) rfl
            (hw ▸ hno) (fun _ h ↦ by cases h)
        exact ⟨[], mem_sGapPrefixLang_iff.mpr (.inl rfl), v, hv, z, hz,
          by rw [List.nil_append, heq]⟩
      · have hrest_no : ∀ u v, rest ≠ u ++ true :: true :: v := fun u v h ↦
          hno (true :: u) v (by rw [hw, h, List.cons_append])
        have hrest_head : ∀ tail, rest ≠ true :: tail := fun tail h ↦
          hno [] tail (by rw [hw, h]; rfl)
        obtain ⟨v, hv, z, hz, heq⟩ :=
          goldenMeanWord_mem_core_append_suffix hinf rest.length rest rfl hrest_no hrest_head
        exact ⟨[true], mem_sGapPrefixLang_iff.mpr (.inr ⟨0, by simp [S₁],
          fun hf ↦ (hinf hf).elim, rfl⟩), v, hv, z, hz, by rw [heq]; rfl⟩
/-- The one-sided **prime-gap subshift** $X_P$ associated with the set of prime numbers
$P = \{p \in \mathbb{N} : p \text{ prime}\}$. -/
def primeGapSubshift : Subshift Bool ℕ := sGapSubshift {p : ℕ | Nat.Prime p}
/-- Definitional expansion of `primeGapSubshift`. -/
theorem primeGapSubshift_def : primeGapSubshift = sGapSubshift {p : ℕ | Nat.Prime p} := rfl
/-- The set of prime numbers `{p : ℕ | Nat.Prime p}` is nontrivial (witnessed by `2` and `3`). -/
theorem primeSet_nontrivial : ({p : ℕ | Nat.Prime p} : Set ℕ).Nontrivial :=
  ⟨2, Nat.prime_two, 3, Nat.prime_three, by decide⟩
/-- The prime-gap subshift is nonempty. -/
theorem primeGapSubshift_nonempty :
    ((primeGapSubshift : Subshift Bool ℕ) : Set (ℕ → Bool)).Nonempty :=
  sGapSubshift_nonempty primeSet_nontrivial.nonempty
end GoldenMeanAndPrimeGap

end Papers.arxiv_2403_15608
