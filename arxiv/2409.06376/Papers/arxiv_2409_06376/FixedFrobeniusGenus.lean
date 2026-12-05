module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. C. Rosales, R. Tapia-Ramos, A.
   Vigneron-Tenorio, "A computational approach to the study of finite-complement submonids of an
   affine cone", arXiv:2409.06376, https://arxiv.org/abs/2409.06376. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.AffineMonoid.ConeSemigroup.MonomialInvariants

/-!
# Section 1: `C`-Semigroups with Fixed Frobenius Element and Genus

This module formalizes Section 1 of Rosales, Tapia-Ramos, and Vigneron-Tenorio,
*A computational approach to the study of finite-complement submonids of an affine cone*
(`arXiv:2409.06376`), proved completely under standard Lean axioms.

## Main declarations

- `semigroupsWithFb`, `semigroupsWithFbGenus`, `semigroupsWithGenus`, `semigroupsWithGenusSmall`,
  `frobeniusSetOfGenus`: the families `\mathfrak{C}(Fb=f)`, `\mathfrak{C}(Fb=f, gen=g)`,
  `\mathfrak{C}(gen=g)`, `\mathfrak{C}(gen=g, se=n)`, and `\mathcal{F}(g)`.
- `deltaSet`, `erratum_EIrreducible_not_addClosed`, `prop_EIrreducible_repaired`: literal
  formalization of Proposition `EIrreducible`, a finite-gap `ℕ²` counterexample showing
  `\Delta(S,f)` is not additively closed for general `S ≠ C`, and the repaired statement when
  `S = C`.
- `prop_S_irred`, `coro_CistoHuecos`: the irreducibility genus criterion and its `ℕ^p` corollary.
- `thm_cacCFG`, `coro_cacCFG`: nonemptiness interval characterization for
  `\mathfrak{C}(Fb=f, gen=g)` via recursive stripping of the multiplicity `m(T_i)`.
- `algCFrGenusStep`, `algComputeCFrGenus`, `thm_algComputeCFrGenus_eq`: exact correctness of
  Algorithm 1 (`AlgcomputeCFrGenus`).
- `erratum_propn_false`, `prop_propn_repaired`, `exampleNota19`, `coro_CoroAgse`, `prop_prosetF`,
  `semigroupsWithGenus_eq_biUnion`, `example_EjFRB_interval`, `example_CoroAgse_4_5`,
  `example_ejemplogenero5`: the small-element count characterization (counterexample to `- 1 - g`
  and repaired `+ 1 - g`), Example `nota19` (`n = 18 > 9 = g`), Corollary `CoroAgse`, Proposition
  `prosetF(g)`, and the Section 1 examples.
-/

public section

namespace Papers.arxiv_2409_06376

open ConeSemigroup

/-! ### Families of `C`-semigroups -/

section Families

variable {p : ℕ}

/-- The family `\mathfrak{C}(Fb = f)` of `C`-semigroups with Frobenius element `f` for `m`. -/
def semigroupsWithFb (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p →₀ ℕ) : Set (AddSubmonoid (Fin p →₀ ℕ)) :=
  {S | HasFrobenius C S ∧ frobenius C S m = f}

/-- Explicit set comprehension unfolding of `semigroupsWithFb`. -/
theorem semigroupsWithFb_def (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p →₀ ℕ) :
    semigroupsWithFb C m f = {S | HasFrobenius C S ∧ frobenius C S m = f} := by rfl

/-- Membership characterization for `semigroupsWithFb`. -/
@[simp]
theorem mem_semigroupsWithFb {C : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    {f : Fin p →₀ ℕ} {S : AddSubmonoid (Fin p →₀ ℕ)} :
    S ∈ semigroupsWithFb C m f ↔ HasFrobenius C S ∧ frobenius C S m = f := by rfl

/-- The family `\mathfrak{C}(Fb = f, gen = g)` of `C`-semigroups with Frobenius `f` and
genus `g`. -/
def semigroupsWithFbGenus (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p →₀ ℕ) (g : ℕ) : Set (AddSubmonoid (Fin p →₀ ℕ)) :=
  {S | S ∈ semigroupsWithFb C m f ∧ genus C S = g}

/-- Explicit set comprehension unfolding of `semigroupsWithFbGenus`. -/
theorem semigroupsWithFbGenus_def (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p →₀ ℕ) (g : ℕ) :
    semigroupsWithFbGenus C m f g = {S | S ∈ semigroupsWithFb C m f ∧ genus C S = g} := by rfl

/-- Membership characterization for `semigroupsWithFbGenus`. -/
@[simp]
theorem mem_semigroupsWithFbGenus {C : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    {f : Fin p →₀ ℕ} {g : ℕ} {S : AddSubmonoid (Fin p →₀ ℕ)} :
    S ∈ semigroupsWithFbGenus C m f g ↔
      HasFrobenius C S ∧ frobenius C S m = f ∧ genus C S = g := by
  exact and_assoc

/-- The family `\mathfrak{C}(gen = g)` of `C`-semigroups of genus `g`. -/
def semigroupsWithGenus (C : AddSubmonoid (Fin p →₀ ℕ)) (g : ℕ) :
    Set (AddSubmonoid (Fin p →₀ ℕ)) :=
  {S | IsConeSemigroup C S ∧ genus C S = g}

/-- Explicit set comprehension unfolding of `semigroupsWithGenus`. -/
theorem semigroupsWithGenus_def (C : AddSubmonoid (Fin p →₀ ℕ)) (g : ℕ) :
    semigroupsWithGenus C g = {S | IsConeSemigroup C S ∧ genus C S = g} := by rfl

/-- Membership characterization for `semigroupsWithGenus`. -/
@[simp]
theorem mem_semigroupsWithGenus {C : AddSubmonoid (Fin p →₀ ℕ)} {g : ℕ}
    {S : AddSubmonoid (Fin p →₀ ℕ)} :
    S ∈ semigroupsWithGenus C g ↔ IsConeSemigroup C S ∧ genus C S = g := by rfl

/-- The family `\mathfrak{C}(gen = g, se = n)` of proper `C`-semigroups of genus `g` with `n`
small elements relative to `m`. -/
def semigroupsWithGenusSmall (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (g n : ℕ) : Set (AddSubmonoid (Fin p →₀ ℕ)) :=
  {S | HasFrobenius C S ∧ genus C S = g ∧ smallCount C S m = n}

/-- Explicit set comprehension unfolding of `semigroupsWithGenusSmall`. -/
theorem semigroupsWithGenusSmall_def (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (g n : ℕ) :
    semigroupsWithGenusSmall C m g n =
      {S | HasFrobenius C S ∧ genus C S = g ∧ smallCount C S m = n} := by rfl

/-- Membership characterization for `semigroupsWithGenusSmall`. -/
@[simp]
theorem mem_semigroupsWithGenusSmall {C : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    {g n : ℕ} {S : AddSubmonoid (Fin p →₀ ℕ)} :
    S ∈ semigroupsWithGenusSmall C m g n ↔
      HasFrobenius C S ∧ genus C S = g ∧ smallCount C S m = n := by rfl

/-- The set `\mathcal{F}(g)` of Frobenius elements of `C`-semigroups of genus `g` for `m`. -/
def frobeniusSetOfGenus (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (g : ℕ) : Set (Fin p →₀ ℕ) :=
  {f | ∃ S ∈ semigroupsWithGenus C g, HasFrobenius C S ∧ frobenius C S m = f}

/-- Explicit set comprehension unfolding of `frobeniusSetOfGenus`. -/
theorem frobeniusSetOfGenus_def (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (g : ℕ) :
    frobeniusSetOfGenus C m g =
      {f | ∃ S ∈ semigroupsWithGenus C g, HasFrobenius C S ∧ frobenius C S m = f} := by rfl

/-- Membership characterization for `frobeniusSetOfGenus`. -/
@[simp]
theorem mem_frobeniusSetOfGenus {C : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    {g : ℕ} {f : Fin p →₀ ℕ} :
    f ∈ frobeniusSetOfGenus C m g ↔
      ∃ S, HasFrobenius C S ∧ frobenius C S m = f ∧ genus C S = g := by
  simp only [frobeniusSetOfGenus_def, Set.mem_ofPred_eq, mem_semigroupsWithGenus]
  exact ⟨fun ⟨S, ⟨_, hg⟩, hF, hf⟩ ↦ ⟨S, hF, hf, hg⟩,
    fun ⟨S, hF, hf, hg⟩ ↦ ⟨S, ⟨hF.isConeSemigroup, hg⟩, hF, hf⟩⟩

end Families

/-! ### Proposition `EIrreducible`: counterexample and sharp repair -/

section EIrreducible

variable {p : ℕ}

/-- The literal set `\Delta(S, f)` from Proposition `EIrreducible` of `arXiv:2409.06376`. -/
noncomputable def deltaSet (C S : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p →₀ ℕ) : Set (Fin p →₀ ℕ) :=
  ((C : Set (Fin p →₀ ℕ)) \ {f}) \
    {x | x ∈ S ∧ x ≠ 0 ∧ coneLe C x f ∧ m.toSyn (2 • x) ≤ m.toSyn f}

/-- Explicit set unfolding of `deltaSet`. -/
theorem deltaSet_def (C S : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p →₀ ℕ) :
    deltaSet C S m f = ((C : Set (Fin p →₀ ℕ)) \ {f}) \
      {x | x ∈ S ∧ x ≠ 0 ∧ coneLe C x f ∧ m.toSyn (2 • x) ≤ m.toSyn f} := by rfl

/-- Membership characterization for `deltaSet`. -/
@[simp]
theorem mem_deltaSet {C S : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    {f x : Fin p →₀ ℕ} :
    x ∈ deltaSet C S m f ↔
      x ∈ C ∧ x ≠ f ∧ ¬ (x ∈ S ∧ x ≠ 0 ∧ coneLe C x f ∧ m.toSyn (2 • x) ≤ m.toSyn f) := by
  simp only [deltaSet_def, Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff,
    Set.mem_ofPred_eq]
  exact and_assoc

/-- The `ℕ²`-semigroup with gaps `{(1, 0), (3, 0)}`, witnessing Erratum 1. -/
def erratum1Semigroup : AddSubmonoid (Fin 2 →₀ ℕ) where
  carrier := {x : Fin 2 →₀ ℕ | x ≠ vec2 1 0 ∧ x ≠ vec2 3 0}
  zero_mem' := by simp [eq_comm, vec2_eq_zero_iff]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, ne_eq] at ha hb ⊢
    have ha' : ¬ (a 0 = 1 ∧ a 1 = 0) ∧ ¬ (a 0 = 3 ∧ a 1 = 0) :=
      ⟨fun h ↦ ha.1 (eq_vec2 a ▸ by simp [h.1, h.2]),
       fun h ↦ ha.2 (eq_vec2 a ▸ by simp [h.1, h.2])⟩
    have hb' : ¬ (b 0 = 1 ∧ b 1 = 0) ∧ ¬ (b 0 = 3 ∧ b 1 = 0) :=
      ⟨fun h ↦ hb.1 (eq_vec2 b ▸ by simp [h.1, h.2]),
       fun h ↦ hb.2 (eq_vec2 b ▸ by simp [h.1, h.2])⟩
    refine ⟨fun h1 ↦ ?_, fun h3 ↦ ?_⟩
    · have h0 : a 0 + b 0 = 1 := by simpa using congrArg (fun v : Fin 2 →₀ ℕ ↦ v 0) h1
      have h1' : a 1 + b 1 = 0 := by simpa using congrArg (fun v : Fin 2 →₀ ℕ ↦ v 1) h1
      omega
    · have h0 : a 0 + b 0 = 3 := by simpa using congrArg (fun v : Fin 2 →₀ ℕ ↦ v 0) h3
      have h1' : a 1 + b 1 = 0 := by simpa using congrArg (fun v : Fin 2 →₀ ℕ ↦ v 1) h3
      omega

/-- Explicit carrier unfolding of `erratum1Semigroup`. -/
theorem erratum1Semigroup_def :
    (erratum1Semigroup : Set (Fin 2 →₀ ℕ)) = {x : Fin 2 →₀ ℕ | x ≠ vec2 1 0 ∧ x ≠ vec2 3 0} := by
  rfl

/-- Membership characterization for `erratum1Semigroup`. -/
@[simp]
theorem mem_erratum1Semigroup {x : Fin 2 →₀ ℕ} :
    x ∈ erratum1Semigroup ↔ x ≠ vec2 1 0 ∧ x ≠ vec2 3 0 := by rfl

/-- `erratum1Semigroup` is a `⊤`-semigroup (generalized numerical semigroup in `ℕ²`). -/
theorem isConeSemigroup_erratum1Semigroup : IsConeSemigroup ⊤ erratum1Semigroup := by
  refine ⟨le_top, ?_⟩
  have hgaps : gaps ⊤ erratum1Semigroup = {vec2 1 0, vec2 3 0} := by
    ext x
    simp only [mem_gaps, AddSubmonoid.mem_top, true_and, mem_erratum1Semigroup, not_and,
      not_not, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ by by_cases hx1 : x = vec2 1 0; exacts [Or.inl hx1, Or.inr (h hx1)],
      fun hx h1 ↦ hx.elim (fun h ↦ (h1 h).elim) id⟩
  change (gaps ⊤ erratum1Semigroup).Finite
  rw [hgaps]
  exact Set.toFinite _

/-- Erratum 1: for `S = erratum1Semigroup` and `f = (5, 0)` under `degLex`, `(1, 0) ∈ Δ(S, f)`
while `(1, 0) + (1, 0) = (2, 0) ∉ Δ(S, f)`, so `Δ(S, f)` is not closed under addition. -/
theorem erratum_EIrreducible_not_addClosed :
    IsConeSemigroup ⊤ erratum1Semigroup ∧
      vec2 1 0 ∈ deltaSet ⊤ erratum1Semigroup (MonomialOrder.degLex (σ := Fin 2)) (vec2 5 0) ∧
      vec2 1 0 + vec2 1 0 ∉
        deltaSet ⊤ erratum1Semigroup (MonomialOrder.degLex (σ := Fin 2)) (vec2 5 0) := by
  refine ⟨isConeSemigroup_erratum1Semigroup, ?_, ?_⟩
  · simp [vec2_inj]
  · intro h
    rw [mem_deltaSet, vec2_add] at h
    apply h.2.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [vec2_inj]
    · simp [vec2_eq_zero_iff]
    · simp [coneLe_top_iff]
    · rw [nsmul_vec2, degLex_vec2_le_iff]; left; decide

/-- Sharp repair of Proposition `EIrreducible`: when `S = C` and `f ∈ C \ {0}`, `deltaSet C C m f`
equals `irreducibleDelta C m f`, which is an irreducible `C`-semigroup with Frobenius `f`. -/
theorem prop_EIrreducible_repaired {C : AddSubmonoid (Fin p →₀ ℕ)} (m : MonomialOrder (Fin p))
    {f : Fin p →₀ ℕ} (hfC : f ∈ C) (hf0 : f ≠ 0) :
    deltaSet C C m f = (irreducibleDelta C m f : Set (Fin p →₀ ℕ)) ∧
      IsIrreducibleConeSemigroup C (irreducibleDelta C m f) ∧
      frobenius C (irreducibleDelta C m f) m = f := by
  refine ⟨?_, isIrreducibleConeSemigroup_irreducibleDelta hfC hf0,
    frobenius_irreducibleDelta hfC hf0⟩
  ext x
  simp only [mem_deltaSet, SetLike.mem_coe, mem_irreducibleDelta_of_ne_zero hf0]
  tauto

end EIrreducible

/-! ### Irreducibility criterion (`S_irred` and `CistoHuecos`) -/

section Irreducibility

variable {p : ℕ}

/-- Proposition `S_irred`: a proper `C`-semigroup `S` with Frobenius `f` is irreducible if and only
if its genus equals `⌈#B_C(f) / 2⌉`. -/
theorem prop_S_irred {C S : AddSubmonoid (Fin p →₀ ℕ)} (m : MonomialOrder (Fin p))
    (hF : HasFrobenius C S) :
    IsIrreducibleConeSemigroup C S ↔
      genus C S = ((coneBox C (frobenius C S m)).ncard + 1) / 2 :=
  isIrreducibleConeSemigroup_iff_genus_eq_ceil_half_coneBox m hF

/-- Corollary `CistoHuecos`: specialization of `prop_S_irred` to `ℕ^p`. -/
theorem coro_CistoHuecos {S : AddSubmonoid (Fin p →₀ ℕ)} (m : MonomialOrder (Fin p))
    (hF : HasFrobenius ⊤ S) :
    IsIrreducibleConeSemigroup ⊤ S ↔
      genus ⊤ S = ((∏ i : Fin p, (frobenius ⊤ S m i + 1)) + 1) / 2 := by
  rw [prop_S_irred m hF, ncard_coneBox_top]

end Irreducibility

/-! ### Theorem `cacCFG` and Corollary `corocacCFG` -/

section ExistenceByFrobeniusAndGenus

variable {p : ℕ}

private noncomputable def stripStep (m : MonomialOrder (Fin p)) (f : Fin p →₀ ℕ)
    (T : AddSubmonoid (Fin p →₀ ℕ)) : AddSubmonoid (Fin p →₀ ℕ) := by
  classical
  exact if h : multiplicity T m ∈ msg T ∧ m.toSyn (multiplicity T m) < m.toSyn f
    then eraseGenerator T h.1 else T

private lemma two_smul_frobenius_ne_zero {C S : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} (hF : HasFrobenius C S) :
    2 • frobenius C S m ≠ 0 := by
  intro h0
  apply frobenius_ne_zero (m := m) hF
  exact Finsupp.ext fun i ↦ by
    have hi := congrArg (fun v : Fin p →₀ ℕ ↦ v i) h0
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.coe_zero,
      Pi.zero_apply] at hi ⊢
    omega

private lemma ne_bot_of_hasFrobenius {C S : AddSubmonoid (Fin p →₀ ℕ)}
    (hF : HasFrobenius C S) : S ≠ ⊥ := by
  let m : MonomialOrder (Fin p) := MonomialOrder.degLex (σ := Fin p)
  intro hbot
  exact two_smul_frobenius_ne_zero (m := m) hF
    (AddSubmonoid.mem_bot.mp (hbot ▸ (frobenius_mem_specialGaps (m := m) hF).2.1))

private lemma exists_nonzero_smallElement_of_genus_lt {C S : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} (hfin : HasFiniteInitialSegments C m) (hF : HasFrobenius C S)
    {f : Fin p →₀ ℕ} (hf : frobenius C S m = f) (hlt : genus C S < frobeniusRank C m f) :
    ∃ y ∈ smallElements C S m, y ≠ 0 := by
  have hcnt := smallCount_add_genus hfin hF
  rw [hf] at hcnt
  have h2 : 2 ≤ smallCount C S m := by omega
  by_contra! hall
  have hsub : smallElements C S m ⊆ {0} := fun y hy ↦ Set.mem_singleton_iff.mpr (hall y hy)
  have hle : smallCount C S m ≤ 1 := by
    rw [smallCount_def, ← Set.ncard_singleton (0 : Fin p →₀ ℕ)]
    exact Set.ncard_le_ncard hsub (Set.finite_singleton 0)
  omega

private lemma stripStep_step {C T : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    (hfin : HasFiniteInitialSegments C m) {f : Fin p →₀ ℕ}
    (hT : T ∈ semigroupsWithFb C m f) (hlt : genus C T < frobeniusRank C m f) :
    stripStep m f T ∈ semigroupsWithFb C m f ∧
      genus C (stripStep m f T) = genus C T + 1 := by
  classical
  obtain ⟨hFT, hfT⟩ := hT
  have hTne : T ≠ ⊥ := ne_bot_of_hasFrobenius hFT
  have hmsg : multiplicity T m ∈ msg T := multiplicity_mem_msg hTne
  obtain ⟨y, hy_small, hy0⟩ := exists_nonzero_smallElement_of_genus_lt hfin hFT hfT hlt
  rw [mem_smallElements, hfT] at hy_small
  have hmlt : m.toSyn (multiplicity T m) < m.toSyn f :=
    lt_of_le_of_lt (multiplicity_le_of_mem hTne hy_small.1 hy0) hy_small.2
  have hstep : stripStep m f T = eraseGenerator T hmsg := by
    rw [stripStep]
    split_ifs with hcond
    · rfl
    · exact (hcond ⟨hmsg, hmlt⟩).elim
  rw [hstep]
  have hCone' : IsConeSemigroup C (eraseGenerator T hmsg) :=
    hFT.isConeSemigroup.eraseGenerator hmsg
  have hgen' : genus C (eraseGenerator T hmsg) = genus C T + 1 :=
    genus_eraseGenerator hFT.isConeSemigroup hmsg
  have hF' : HasFrobenius C (eraseGenerator T hmsg) :=
    hasFrobenius_iff_genus_pos.mpr ⟨hCone', by omega⟩
  have hf' : frobenius C (eraseGenerator T hmsg) m = f :=
    (frobenius_eraseGenerator hFT.isConeSemigroup hFT hmsg (hfT ▸ hmlt)).trans hfT
  exact ⟨⟨hF', hf'⟩, hgen'⟩

private lemma stripStep_iterate {C : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    (hfin : HasFiniteInitialSegments C m) {f : Fin p →₀ ℕ} (hfC : f ∈ C) (hf0 : f ≠ 0) :
    ∀ k : ℕ, ((coneBox C f).ncard + 1) / 2 + k ≤ frobeniusRank C m f →
      (stripStep m f)^[k] (irreducibleDelta C m f) ∈
        semigroupsWithFbGenus C m f (((coneBox C f).ncard + 1) / 2 + k)
  | 0, _ => by
    simp only [Function.iterate_zero, id_eq, add_zero, mem_semigroupsWithFbGenus]
    exact ⟨hasFrobenius_irreducibleDelta hfC hf0, frobenius_irreducibleDelta hfC hf0,
      genus_irreducibleDelta hfC hf0⟩
  | k + 1, hk => by
    have hk' : ((coneBox C f).ncard + 1) / 2 + k ≤ frobeniusRank C m f := by omega
    have ih := stripStep_iterate hfin hfC hf0 k hk'
    rw [mem_semigroupsWithFbGenus] at ih
    have hlt : genus C ((stripStep m f)^[k] (irreducibleDelta C m f)) < frobeniusRank C m f := by
      omega
    have hstep := stripStep_step hfin ⟨ih.1, ih.2.1⟩ hlt
    rw [Function.iterate_succ_apply', mem_semigroupsWithFbGenus]
    exact ⟨hstep.1.1, hstep.1.2, by omega⟩

/-- Theorem `cacCFG`: there exists a `C`-semigroup with Frobenius element `f ∈ C \ {0}` and
genus `g` if and only if `⌈#B_C(f) / 2⌉ ≤ g ≤ N(f)`. -/
theorem thm_cacCFG {C : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    (hfin : HasFiniteInitialSegments C m) {f : Fin p →₀ ℕ} (hfC : f ∈ C) (hf0 : f ≠ 0)
    {g : ℕ} :
    (semigroupsWithFbGenus C m f g).Nonempty ↔
      ((coneBox C f).ncard + 1) / 2 ≤ g ∧ g ≤ frobeniusRank C m f := by
  constructor
  · rintro ⟨S, hS⟩
    rw [mem_semigroupsWithFbGenus] at hS
    obtain ⟨hF, hfS, hgS⟩ := hS
    have hlo : ((coneBox C f).ncard + 1) / 2 ≤ g :=
      hgS ▸ ceil_half_coneBox_le_genus hF.isConeSemigroup (hfS ▸ frobenius_mem_gaps hF)
    have hhi : g ≤ frobeniusRank C m f :=
      hgS ▸ hfS ▸ genus_le_frobeniusRank hfin hF
    exact ⟨hlo, hhi⟩
  · rintro ⟨hlo, hhi⟩
    let k := g - ((coneBox C f).ncard + 1) / 2
    have hk : ((coneBox C f).ncard + 1) / 2 + k ≤ frobeniusRank C m f := by omega
    have hmem := stripStep_iterate hfin hfC hf0 k hk
    have heq : ((coneBox C f).ncard + 1) / 2 + k = g := by omega
    exact ⟨_, heq ▸ hmem⟩

/-- Corollary `corocacCFG`: specialization of `thm_cacCFG` to `ℕ^p`. -/
theorem coro_cacCFG {m : MonomialOrder (Fin p)} (hfin : HasFiniteInitialSegments ⊤ m)
    {f : Fin p →₀ ℕ} (hf0 : f ≠ 0) {g : ℕ} :
    (semigroupsWithFbGenus ⊤ m f g).Nonempty ↔
      ((∏ i : Fin p, (f i + 1)) + 1) / 2 ≤ g ∧ g ≤ frobeniusRank ⊤ m f := by
  rw [thm_cacCFG hfin trivial hf0, ncard_coneBox_top]

end ExistenceByFrobeniusAndGenus

/-! ### Algorithm 1 (`AlgcomputeCFrGenus`) and exact correctness -/

section Algorithm1

variable {p : ℕ}

/-- One reverse-tree step of Algorithm 1: from each `T ∈ A`, adjoin every special gap `x ≠ f` of
`T` strictly below `multiplicity T m` in `m`. -/
noncomputable def algCFrGenusStep (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p →₀ ℕ) (A : Set (AddSubmonoid (Fin p →₀ ℕ))) :
    Set (AddSubmonoid (Fin p →₀ ℕ)) :=
  {S | ∃ T ∈ A, ∃ x, ∃ hx : x ∈ specialGaps C T,
    x ≠ f ∧ m.toSyn x < m.toSyn (multiplicity T m) ∧ S = adjoinSpecialGap hx}

/-- Explicit set comprehension unfolding of `algCFrGenusStep`. -/
theorem algCFrGenusStep_def (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p →₀ ℕ) (A : Set (AddSubmonoid (Fin p →₀ ℕ))) :
    algCFrGenusStep C m f A =
      {S | ∃ T ∈ A, ∃ x, ∃ hx : x ∈ specialGaps C T,
        x ≠ f ∧ m.toSyn x < m.toSyn (multiplicity T m) ∧ S = adjoinSpecialGap hx} := by rfl

/-- Membership characterization for `algCFrGenusStep`. -/
@[simp]
theorem mem_algCFrGenusStep {C : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    {f : Fin p →₀ ℕ} {A : Set (AddSubmonoid (Fin p →₀ ℕ))} {S : AddSubmonoid (Fin p →₀ ℕ)} :
    S ∈ algCFrGenusStep C m f A ↔
      ∃ T ∈ A, ∃ x, ∃ hx : x ∈ specialGaps C T,
        x ≠ f ∧ m.toSyn x < m.toSyn (multiplicity T m) ∧ S = adjoinSpecialGap hx := by rfl

/-- Algorithm 1 (`AlgcomputeCFrGenus`): iterates `algCFrGenusStep C m f` for `N(f) - g` steps from
`{deltaOrdinary C m f}` when `g ∈ ⟦⌈#B_C(f)/2⌉, N(f)⟧`, and returns `∅` otherwise. -/
noncomputable def algComputeCFrGenus (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p →₀ ℕ) (g : ℕ) : Set (AddSubmonoid (Fin p →₀ ℕ)) :=
  if ((coneBox C f).ncard + 1) / 2 ≤ g ∧ g ≤ frobeniusRank C m f then
    (algCFrGenusStep C m f)^[frobeniusRank C m f - g] {deltaOrdinary C m f}
  else ∅

/-- Explicit definition unfolding of `algComputeCFrGenus`. -/
theorem algComputeCFrGenus_def (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p →₀ ℕ) (g : ℕ) :
    algComputeCFrGenus C m f g =
      if ((coneBox C f).ncard + 1) / 2 ≤ g ∧ g ≤ frobeniusRank C m f then
        (algCFrGenusStep C m f)^[frobeniusRank C m f - g] {deltaOrdinary C m f}
      else ∅ := by rfl

/-- Simplification of `algComputeCFrGenus` when `g` lies in the feasibility interval. -/
theorem algComputeCFrGenus_of_mem_interval (C : AddSubmonoid (Fin p →₀ ℕ))
    (m : MonomialOrder (Fin p)) (f : Fin p →₀ ℕ) {g : ℕ}
    (hg : ((coneBox C f).ncard + 1) / 2 ≤ g ∧ g ≤ frobeniusRank C m f) :
    algComputeCFrGenus C m f g =
      (algCFrGenusStep C m f)^[frobeniusRank C m f - g] {deltaOrdinary C m f} := by
  rw [algComputeCFrGenus_def]
  exact ite_eq_left_iff.mpr fun hnot ↦ (hnot hg).elim

/-- Simplification of `algComputeCFrGenus` outside the feasibility interval. -/
theorem algComputeCFrGenus_of_not_mem_interval (C : AddSubmonoid (Fin p →₀ ℕ))
    (m : MonomialOrder (Fin p)) (f : Fin p →₀ ℕ) {g : ℕ}
    (hg : ¬ (((coneBox C f).ncard + 1) / 2 ≤ g ∧ g ≤ frobeniusRank C m f)) :
    algComputeCFrGenus C m f g = ∅ := by
  rw [algComputeCFrGenus_def]
  exact ite_eq_right_iff.mpr fun hpos ↦ (hg hpos).elim

private lemma semigroupsWithFbGenus_frobeniusRank_eq_singleton
    {C : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    (hfin : HasFiniteInitialSegments C m) {f : Fin p →₀ ℕ} (hfC : f ∈ C) (hf0 : f ≠ 0) :
    semigroupsWithFbGenus C m f (frobeniusRank C m f) = {deltaOrdinary C m f} := by
  ext S
  rw [mem_semigroupsWithFbGenus, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hFS, hfS, hgS⟩
    have hcnt := smallCount_add_genus hfin hFS
    rw [hfS, hgS] at hcnt
    have hsc : smallCount C S m = 1 := by omega
    have hsmall_eq : smallElements C S m = {0} := by
      have hsub : {0} ⊆ smallElements C S m :=
        Set.singleton_subset_iff.mpr (zero_mem_smallElements hFS)
      have hcard_le : (smallElements C S m).ncard ≤ ({0} : Set (Fin p →₀ ℕ)).ncard := by
        rw [← smallCount_def, hsc, Set.ncard_singleton]
      exact (Set.eq_of_subset_of_ncard_le hsub hcard_le (finite_smallElements hfin hFS)).symm
    ext x
    rw [mem_deltaOrdinary]
    constructor
    · intro hxS
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · refine Or.inr ⟨hFS.isConeSemigroup.le hxS, ?_⟩
        by_contra! hle
        rcases lt_or_eq_of_le hle with hlt | heq
        · have hx_small : x ∈ smallElements C S m := mem_smallElements.mpr ⟨hxS, hfS ▸ hlt⟩
          rw [hsmall_eq, Set.mem_singleton_iff] at hx_small
          exact hx0 hx_small
        · have hxf : x = f := m.toSyn.injective heq
          exact (hfS ▸ frobenius_mem_gaps hFS).2 (hxf ▸ hxS)
    · rintro (rfl | ⟨hxC, hlt⟩)
      · exact S.zero_mem
      · exact mem_of_frobenius_lt hFS hxC (hfS ▸ hlt)
  · rintro rfl
    exact ⟨hasFrobenius_deltaOrdinary hfin hfC hf0, frobenius_deltaOrdinary hfin hfC hf0,
      genus_deltaOrdinary hfin hfC hf0⟩

private lemma algCFrGenusStep_semigroupsWithFbGenus
    {C : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    (hfin : HasFiniteInitialSegments C m) {f : Fin p →₀ ℕ} {g : ℕ}
    (hg0 : 0 < g) (hgN : g + 1 ≤ frobeniusRank C m f) :
    algCFrGenusStep C m f (semigroupsWithFbGenus C m f (g + 1)) =
      semigroupsWithFbGenus C m f g := by
  ext S
  rw [mem_algCFrGenusStep, mem_semigroupsWithFbGenus]
  constructor
  · rintro ⟨T, hT, x, hxSG, hxf, -, rfl⟩
    rw [mem_semigroupsWithFbGenus] at hT
    obtain ⟨hFT, hfT, hgT⟩ := hT
    have hCone' : IsConeSemigroup C (adjoinSpecialGap hxSG) :=
      hFT.isConeSemigroup.adjoinSpecialGap hxSG
    have hgen' : genus C (adjoinSpecialGap hxSG) = g := by
      rw [genus_adjoinSpecialGap hFT.isConeSemigroup hxSG, hgT]; omega
    have hF' : HasFrobenius C (adjoinSpecialGap hxSG) :=
      hasFrobenius_iff_genus_pos.mpr ⟨hCone', hgen' ▸ hg0⟩
    have hf' : frobenius C (adjoinSpecialGap hxSG) m = f :=
      (frobenius_adjoinSpecialGap hFT.isConeSemigroup hFT hxSG (hfT ▸ hxf)).trans hfT
    exact ⟨hF', hf', hgen'⟩
  · rintro ⟨hFS, hfS, hgS⟩
    have hSne : S ≠ ⊥ := ne_bot_of_hasFrobenius hFS
    have hltN : genus C S < frobeniusRank C m f := by omega
    obtain ⟨y, hy_small, hy0⟩ := exists_nonzero_smallElement_of_genus_lt hfin hFS hfS hltN
    rw [mem_smallElements, hfS] at hy_small
    set μ := multiplicity S m
    have hμ_msg : μ ∈ msg S := multiplicity_mem_msg hSne
    have hμ_lt_f : m.toSyn μ < m.toSyn f :=
      lt_of_le_of_lt (multiplicity_le_of_mem hSne hy_small.1 hy0) hy_small.2
    have hμ_ne_f : μ ≠ f := fun heq ↦ (lt_irrefl (m.toSyn f)) (heq ▸ hμ_lt_f)
    set T := eraseGenerator S hμ_msg
    have hTCone : IsConeSemigroup C T := hFS.isConeSemigroup.eraseGenerator hμ_msg
    have hTgen : genus C T = g + 1 := by
      rw [genus_eraseGenerator hFS.isConeSemigroup hμ_msg, hgS]
    have hFT : HasFrobenius C T := hasFrobenius_iff_genus_pos.mpr ⟨hTCone, by omega⟩
    have hfT : frobenius C T m = f :=
      (frobenius_eraseGenerator hFS.isConeSemigroup hFS hμ_msg (hfS ▸ hμ_lt_f)).trans hfS
    have hμ_gapsT : μ ∈ gaps C T := by
      rw [gaps_eraseGenerator hFS.isConeSemigroup.le hμ_msg]
      exact Set.mem_insert μ _
    have hS_eq_ins : (S : Set (Fin p →₀ ℕ)) = insert μ (T : Set (Fin p →₀ ℕ)) := by
      ext z
      simp only [SetLike.mem_coe, Set.mem_insert_iff, T, mem_eraseGenerator]
      by_cases hzu : z = μ
      · subst hzu; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hμ_msg.1⟩
      · simp [hzu]
    have hμ_SG : μ ∈ specialGaps C T := mem_specialGaps_of_insert_submonoid hμ_gapsT hS_eq_ins
    have hTne : T ≠ ⊥ := ne_bot_of_hasFrobenius hFT
    have hmT_memS : multiplicity T m ∈ S := eraseGenerator_le hμ_msg (multiplicity_mem hTne)
    have hmT_ne0 : multiplicity T m ≠ 0 := multiplicity_ne_zero hTne
    have hmT_neμ : multiplicity T m ≠ μ :=
      ((mem_eraseGenerator hμ_msg).mp (multiplicity_mem hTne)).2
    have hμ_lt_mT : m.toSyn μ < m.toSyn (multiplicity T m) :=
      lt_of_le_of_ne (multiplicity_le_of_mem hSne hmT_memS hmT_ne0)
        (mt m.toSyn.injective.eq_iff.mp hmT_neμ.symm)
    have hS_eq : S = adjoinSpecialGap hμ_SG := by
      apply SetLike.coe_set_eq.mp
      rw [adjoinSpecialGap_def, hS_eq_ins]
    exact ⟨T, mem_semigroupsWithFbGenus.mpr ⟨hFT, hfT, hTgen⟩, μ, hμ_SG, hμ_ne_f, hμ_lt_mT,
      hS_eq⟩

private lemma algCFrGenusStep_iterate_eq {C : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} (hfin : HasFiniteInitialSegments C m) {f : Fin p →₀ ℕ}
    (hfC : f ∈ C) (hf0 : f ≠ 0) {g : ℕ} (hg : 0 < g) (hhi : g ≤ frobeniusRank C m f) :
    ∀ k : ℕ, k ≤ frobeniusRank C m f - g →
      (algCFrGenusStep C m f)^[k] {deltaOrdinary C m f} =
        semigroupsWithFbGenus C m f (frobeniusRank C m f - k)
  | 0, _ => by
    simp only [Function.iterate_zero, id_eq, Nat.sub_zero]
    exact (semigroupsWithFbGenus_frobeniusRank_eq_singleton hfin hfC hf0).symm
  | k + 1, hk => by
    have hk' : k ≤ frobeniusRank C m f - g := by omega
    rw [Function.iterate_succ_apply', algCFrGenusStep_iterate_eq hfin hfC hf0 hg hhi k hk']
    have hsub_pos : 0 < frobeniusRank C m f - (k + 1) := by omega
    have hsub_add : frobeniusRank C m f - (k + 1) + 1 = frobeniusRank C m f - k := by omega
    have hsub_le : frobeniusRank C m f - (k + 1) + 1 ≤ frobeniusRank C m f := by omega
    rw [← hsub_add]
    exact algCFrGenusStep_semigroupsWithFbGenus hfin hsub_pos hsub_le

/-- Exact correctness of Algorithm 1 (`AlgcomputeCFrGenus`): under `HasFiniteInitialSegments C m`,
`algComputeCFrGenus C m f g = semigroupsWithFbGenus C m f g` for every `f ∈ C \ {0}` and
`0 < g`. -/
theorem thm_algComputeCFrGenus_eq {C : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    (hfin : HasFiniteInitialSegments C m) {f : Fin p →₀ ℕ} (hfC : f ∈ C) (hf0 : f ≠ 0)
    {g : ℕ} (hg : 0 < g) :
    algComputeCFrGenus C m f g = semigroupsWithFbGenus C m f g := by
  by_cases hInt : ((coneBox C f).ncard + 1) / 2 ≤ g ∧ g ≤ frobeniusRank C m f
  · rw [algComputeCFrGenus_of_mem_interval C m f hInt]
    have h := algCFrGenusStep_iterate_eq hfin hfC hf0 hg hInt.2 (frobeniusRank C m f - g) le_rfl
    have heq : frobeniusRank C m f - (frobeniusRank C m f - g) = g := by omega
    rwa [heq] at h
  · rw [algComputeCFrGenus_of_not_mem_interval C m f hInt]
    have hnot : ¬ (semigroupsWithFbGenus C m f g).Nonempty :=
      mt (thm_cacCFG hfin hfC hf0).mp hInt
    exact (Set.not_nonempty_iff_eq_empty.mp hnot).symm

end Algorithm1

/-! ### Small elements, Erratum 2 (`propn(s)`), Example `nota19`, `CoroAgse`, and `prosetF(g)` -/

section SmallElementsAndFrobeniusSet

variable {p : ℕ}

/-- Erratum 2: Proposition `propn(s)` of `arXiv:2409.06376` states `n(S) = N(f) - 1 - g` instead of
`n(S) = N(f) + 1 - g`. At `C = ⊤ ⊆ ℕ²`, `m = degLex`, `f = (2, 2)`, `g = 5`, the irreducible
semigroup `Δ(⊤, (2, 2))` has genus `5` (`⌈9/2⌉ = 5 ≤ 12`), Frobenius `(2, 2)`, and `8` small
elements, whereas `N(2, 2) - 1 - 5 = 6 ≠ 8`. -/
theorem erratum_propn_false :
    ((coneBox (⊤ : AddSubmonoid (Fin 2 →₀ ℕ)) (vec2 2 2)).ncard + 1) / 2 = 5 ∧
      frobeniusRank ⊤ (MonomialOrder.degLex (σ := Fin 2)) (vec2 2 2) = 12 ∧
      irreducibleDelta ⊤ (MonomialOrder.degLex (σ := Fin 2)) (vec2 2 2) ∈
        semigroupsWithFbGenus ⊤ (MonomialOrder.degLex (σ := Fin 2)) (vec2 2 2) 5 ∧
      smallCount ⊤ (irreducibleDelta ⊤ (MonomialOrder.degLex (σ := Fin 2)) (vec2 2 2))
        (MonomialOrder.degLex (σ := Fin 2)) = 8 ∧
      frobeniusRank ⊤ (MonomialOrder.degLex (σ := Fin 2)) (vec2 2 2) - 1 - 5 = 6 ∧
      smallCount ⊤ (irreducibleDelta ⊤ (MonomialOrder.degLex (σ := Fin 2)) (vec2 2 2))
        (MonomialOrder.degLex (σ := Fin 2)) ≠
        frobeniusRank ⊤ (MonomialOrder.degLex (σ := Fin 2)) (vec2 2 2) - 1 - 5 := by
  have hf0 : vec2 2 2 ≠ 0 := by simp [vec2_eq_zero_iff]
  have hB : ((coneBox (⊤ : AddSubmonoid (Fin 2 →₀ ℕ)) (vec2 2 2)).ncard + 1) / 2 = 5 := by
    rw [ncard_coneBox_top, Fin.prod_univ_two]; simp
  have hN : frobeniusRank ⊤ (MonomialOrder.degLex (σ := Fin 2)) (vec2 2 2) = 12 := by
    rw [frobeniusRank_top_degLex_vec2]
  have hF := hasFrobenius_irreducibleDelta (C := ⊤)
    (m := MonomialOrder.degLex (σ := Fin 2)) trivial hf0
  have hfr := frobenius_irreducibleDelta (C := ⊤)
    (m := MonomialOrder.degLex (σ := Fin 2)) trivial hf0
  have hgen : genus ⊤ (irreducibleDelta ⊤ (MonomialOrder.degLex (σ := Fin 2)) (vec2 2 2)) = 5 :=
    (genus_irreducibleDelta trivial hf0).trans hB
  have hcnt := smallCount_add_genus (hasFiniteInitialSegments_degLex ⊤) hF
  rw [hfr, hgen, hN] at hcnt
  have hsc : smallCount ⊤ (irreducibleDelta ⊤ (MonomialOrder.degLex (σ := Fin 2)) (vec2 2 2))
      (MonomialOrder.degLex (σ := Fin 2)) = 8 := by omega
  refine ⟨hB, hN, mem_semigroupsWithFbGenus.mpr ⟨hF, hfr, hgen⟩, hsc, by rw [hN],
    by rw [hsc, hN]; decide⟩

/-- Sharp repair of Proposition `propn(s)`: for any `C`-semigroup `S`, `f ∈ C`, and `g > 0`,
`S ∈ semigroupsWithFbGenus C m f g` if and only if `smallCount C S m = frobeniusRank C m f + 1 - g`
and `genus C S = g`. -/
theorem prop_propn_repaired {C S : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    (hfin : HasFiniteInitialSegments C m) {f : Fin p →₀ ℕ} (hfC : f ∈ C)
    {g : ℕ} (hg : 0 < g) (hS : IsConeSemigroup C S) :
    S ∈ semigroupsWithFbGenus C m f g ↔
      smallCount C S m = frobeniusRank C m f + 1 - g ∧ genus C S = g := by
  rw [mem_semigroupsWithFbGenus]
  constructor
  · rintro ⟨hF, hfS, hgS⟩
    have hcnt := smallCount_add_genus hfin hF
    rw [hfS, hgS] at hcnt
    exact ⟨by omega, hgS⟩
  · rintro ⟨hsc, hgS⟩
    have hF : HasFrobenius C S := hasFrobenius_iff_genus_pos.mpr ⟨hS, hgS ▸ hg⟩
    have h1 : 1 ≤ smallCount C S m := one_le_smallCount hfin hF
    have hcnt := smallCount_add_genus hfin hF
    have hg_le : g ≤ frobeniusRank C m f := by omega
    have hrank_eq : frobeniusRank C m (frobenius C S m) = frobeniusRank C m f := by omega
    have hf_eq : frobenius C S m = f :=
      frobeniusRank_injOn hfin (frobenius_mem_cone hF) hfC hrank_eq
    exact ⟨hF, hf_eq, hgS⟩

/-- The `ℕ²`-semigroup from Example `nota19` (Figure `Ej_19.pdf`), with gaps
`{(1, 0), (1, 1), (1, 2), (1, 3), (3, 0), (3, 1), (3, 2), (5, 0), (5, 1)}`. -/
def exampleNota19 : AddSubmonoid (Fin 2 →₀ ℕ) where
  carrier :=
    {x : Fin 2 →₀ ℕ | ¬ ((x 0 = 1 ∧ x 1 ≤ 3) ∨ (x 0 = 3 ∧ x 1 ≤ 2) ∨ (x 0 = 5 ∧ x 1 ≤ 1))}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Finsupp.coe_add, Pi.add_apply] at ha hb ⊢
    omega

/-- Explicit carrier description of `exampleNota19`. -/
theorem exampleNota19_def :
    (exampleNota19 : Set (Fin 2 →₀ ℕ)) =
      {x : Fin 2 →₀ ℕ | ¬ ((x 0 = 1 ∧ x 1 ≤ 3) ∨ (x 0 = 3 ∧ x 1 ≤ 2) ∨ (x 0 = 5 ∧ x 1 ≤ 1))} := by
  rfl

/-- Membership characterization for `exampleNota19`. -/
@[simp]
theorem mem_exampleNota19 {x : Fin 2 →₀ ℕ} :
    x ∈ exampleNota19 ↔
      ¬ ((x 0 = 1 ∧ x 1 ≤ 3) ∨ (x 0 = 3 ∧ x 1 ≤ 2) ∨ (x 0 = 5 ∧ x 1 ≤ 1)) := by rfl

private def exampleNota19GapPairs : Finset (ℕ × ℕ) :=
  {(1, 0), (1, 1), (1, 2), (1, 3), (3, 0), (3, 1), (3, 2), (5, 0), (5, 1)}

private lemma exampleNota19GapPairs_mem_iff {a b : ℕ} (ha : a < 6) (hb : b < 4) :
    (a, b) ∈ exampleNota19GapPairs ↔
      (a = 1 ∧ b ≤ 3) ∨ (a = 3 ∧ b ≤ 2) ∨ (a = 5 ∧ b ≤ 1) := by
  have h : ∀ (u : Fin 6) (v : Fin 4),
      (u.val, v.val) ∈ exampleNota19GapPairs ↔
        (u.val = 1 ∧ v.val ≤ 3) ∨ (u.val = 3 ∧ v.val ≤ 2) ∨ (u.val = 5 ∧ v.val ≤ 1) := by
    decide
  exact h ⟨a, ha⟩ ⟨b, hb⟩

private lemma mem_gaps_exampleNota19_iff {x : Fin 2 →₀ ℕ} :
    x ∈ gaps ⊤ exampleNota19 ↔
      x ∈ (fun q : ℕ × ℕ ↦ vec2 q.1 q.2) '' (exampleNota19GapPairs : Set (ℕ × ℕ)) := by
  rw [eq_vec2 x]
  simp only [mem_gaps, AddSubmonoid.mem_top, true_and, mem_exampleNota19, not_not,
    vec2_apply_zero, vec2_apply_one, Set.mem_image, Finset.mem_coe, vec2_inj]
  constructor
  · intro h
    have hx0 : x 0 < 6 := by omega
    have hx1 : x 1 < 4 := by omega
    exact ⟨(x 0, x 1), (exampleNota19GapPairs_mem_iff hx0 hx1).mpr h, rfl, rfl⟩
  · rintro ⟨⟨a, b⟩, hab, ha, hb⟩
    rw [← ha, ← hb]
    have hsub : ∀ p ∈ exampleNota19GapPairs,
        (p.1 = 1 ∧ p.2 ≤ 3) ∨ (p.1 = 3 ∧ p.2 ≤ 2) ∨ (p.1 = 5 ∧ p.2 ≤ 1) := by decide
    exact hsub (a, b) hab

/-- `exampleNota19` is a `⊤`-semigroup (generalized numerical semigroup in `ℕ²`). -/
theorem isConeSemigroup_exampleNota19 : IsConeSemigroup ⊤ exampleNota19 := by
  refine ⟨le_top, ?_⟩
  have hgaps : gaps ⊤ exampleNota19 =
      (fun q : ℕ × ℕ ↦ vec2 q.1 q.2) '' (exampleNota19GapPairs : Set (ℕ × ℕ)) :=
    Set.ext fun _ ↦ mem_gaps_exampleNota19_iff
  change (gaps ⊤ exampleNota19).Finite
  rw [hgaps]
  exact exampleNota19GapPairs.finite_toSet.image _

/-- The genus of `exampleNota19` is `9`. -/
theorem genus_exampleNota19 : genus ⊤ exampleNota19 = 9 := by
  have hgaps : gaps ⊤ exampleNota19 =
      (fun q : ℕ × ℕ ↦ vec2 q.1 q.2) '' (exampleNota19GapPairs : Set (ℕ × ℕ)) :=
    Set.ext fun _ ↦ mem_gaps_exampleNota19_iff
  have hinj : Function.Injective (fun q : ℕ × ℕ ↦ vec2 q.1 q.2) := fun q₁ q₂ h ↦ by
    rw [vec2_inj] at h; exact Prod.ext h.1 h.2
  rw [genus_def, hgaps, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]
  decide

/-- The `degLex`-Frobenius element of `exampleNota19` is `(5, 1)`. -/
theorem frobenius_exampleNota19 :
    frobenius ⊤ exampleNota19 (MonomialOrder.degLex (σ := Fin 2)) = vec2 5 1 := by
  have hF : HasFrobenius ⊤ exampleNota19 :=
    hasFrobenius_iff_genus_pos.mpr
      ⟨isConeSemigroup_exampleNota19, by rw [genus_exampleNota19]; decide⟩
  refine (frobenius_eq_iff hF).mpr ⟨?_, fun x hx ↦ ?_⟩
  · simp [mem_gaps]
  · rw [eq_vec2 x, degLex_vec2_le_iff]
    simp only [mem_gaps, AddSubmonoid.mem_top, true_and, mem_exampleNota19, not_not] at hx
    omega

/-- The `degLex`-small-element count `n(S)` of `exampleNota19` is `18`. -/
theorem smallCount_exampleNota19 :
    smallCount ⊤ exampleNota19 (MonomialOrder.degLex (σ := Fin 2)) = 18 := by
  have hF : HasFrobenius ⊤ exampleNota19 :=
    hasFrobenius_iff_genus_pos.mpr
      ⟨isConeSemigroup_exampleNota19, by rw [genus_exampleNota19]; decide⟩
  have hcnt := smallCount_add_genus (hasFiniteInitialSegments_degLex ⊤) hF
  rw [frobenius_exampleNota19, genus_exampleNota19, frobeniusRank_top_degLex_vec2] at hcnt
  omega

/-- Example `nota19` witnesses `genus < smallCount` (`9 < 18`). -/
theorem exampleNota19_genus_lt_smallCount :
    genus ⊤ exampleNota19 <
      smallCount ⊤ exampleNota19 (MonomialOrder.degLex (σ := Fin 2)) := by
  rw [genus_exampleNota19, smallCount_exampleNota19]
  decide

/-- Corollary `CoroAgse`: for positive `g, n` and `f ∈ C` with `N(f) = g + n - 1`,
`\mathfrak{C}(gen = g, se = n) = \mathfrak{C}(Fb = f, gen = g)`. -/
theorem coro_CoroAgse {C : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    (hfin : HasFiniteInitialSegments C m) {g n : ℕ} (hg : 0 < g) (hn : 0 < n)
    {f : Fin p →₀ ℕ} (hfC : f ∈ C) (hfN : frobeniusRank C m f = g + n - 1) :
    semigroupsWithGenusSmall C m g n = semigroupsWithFbGenus C m f g := by
  ext S
  rw [mem_semigroupsWithGenusSmall]
  constructor
  · rintro ⟨hFS, hgS, hscS⟩
    refine (prop_propn_repaired hfin hfC hg hFS.isConeSemigroup).mpr ⟨?_, hgS⟩
    omega
  · intro hmem
    have hF : HasFrobenius C S := (mem_semigroupsWithFbGenus.mp hmem).1
    have hrep := (prop_propn_repaired hfin hfC hg hF.isConeSemigroup).mp hmem
    exact ⟨hF, hrep.2, by omega⟩

/-- Proposition `prosetF(g)`: for any positive integer `g`,
`\mathcal{F}(g) = {f ∈ C | ⌈#B_C(f) / 2⌉ ≤ g ≤ N(f)}`. -/
theorem prop_prosetF {C : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    (hfin : HasFiniteInitialSegments C m) {g : ℕ} (hg : 0 < g) :
    frobeniusSetOfGenus C m g =
      {f | f ∈ C ∧ ((coneBox C f).ncard + 1) / 2 ≤ g ∧ g ≤ frobeniusRank C m f} := by
  ext f
  rw [mem_frobeniusSetOfGenus, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨S, hFS, hfS, hgS⟩
    have hfC : f ∈ C := hfS ▸ frobenius_mem_cone hFS
    have hf0 : f ≠ 0 := hfS ▸ frobenius_ne_zero hFS
    have hne : (semigroupsWithFbGenus C m f g).Nonempty :=
      ⟨S, mem_semigroupsWithFbGenus.mpr ⟨hFS, hfS, hgS⟩⟩
    exact ⟨hfC, (thm_cacCFG hfin hfC hf0).mp hne⟩
  · rintro ⟨hfC, hlo, hhi⟩
    have hf0 : f ≠ 0 := (frobeniusRank_pos_iff hfin hfC).mp (by omega)
    obtain ⟨S, hS⟩ := (thm_cacCFG hfin hfC hf0).mpr ⟨hlo, hhi⟩
    rw [mem_semigroupsWithFbGenus] at hS
    exact ⟨S, hS⟩

/-- Decomposition of `\mathfrak{C}(gen = g)` as the union of `\mathfrak{C}(Fb = f, gen = g)` over
`f ∈ \mathcal{F}(g)` for `g > 0`. -/
theorem semigroupsWithGenus_eq_biUnion (C : AddSubmonoid (Fin p →₀ ℕ))
    (m : MonomialOrder (Fin p)) {g : ℕ} (hg : 0 < g) :
    semigroupsWithGenus C g =
      ⋃ f ∈ frobeniusSetOfGenus C m g, semigroupsWithFbGenus C m f g := by
  ext S
  simp only [mem_semigroupsWithGenus, Set.mem_iUnion, mem_frobeniusSetOfGenus,
    mem_semigroupsWithFbGenus, exists_prop]
  constructor
  · rintro ⟨hS, hgS⟩
    have hF : HasFrobenius C S := hasFrobenius_iff_genus_pos.mpr ⟨hS, hgS ▸ hg⟩
    exact ⟨frobenius C S m, ⟨S, hF, rfl, hgS⟩, hF, rfl, hgS⟩
  · rintro ⟨_, _, hF, _, hgS⟩
    exact ⟨hF.isConeSemigroup, hgS⟩

/-- Sanity check for Example `EjFRB`: for `f = (2, 2)` in `ℕ²` with `degLex`,
`⌈#B(2, 2) / 2⌉ = 5` and `N(2, 2) = 12`. -/
theorem example_EjFRB_interval :
    ((coneBox (⊤ : AddSubmonoid (Fin 2 →₀ ℕ)) (vec2 2 2)).ncard + 1) / 2 = 5 ∧
      frobeniusRank ⊤ (MonomialOrder.degLex (σ := Fin 2)) (vec2 2 2) = 12 := by
  refine ⟨?_, ?_⟩
  · rw [ncard_coneBox_top, Fin.prod_univ_two]; simp
  · rw [frobeniusRank_top_degLex_vec2]

/-- Instance of Corollary `CoroAgse` from Section 1: `\mathfrak{C}(gen = 4, se = 5)` equals
`\mathfrak{C}(Fb = (2, 1), gen = 4)` in `ℕ²` with `degLex`. -/
theorem example_CoroAgse_4_5 :
    semigroupsWithGenusSmall ⊤ (MonomialOrder.degLex (σ := Fin 2)) 4 5 =
      semigroupsWithFbGenus ⊤ (MonomialOrder.degLex (σ := Fin 2)) (vec2 2 1) 4 :=
  coro_CoroAgse (hasFiniteInitialSegments_degLex ⊤) (by decide) (by decide) trivial
    (by rw [frobeniusRank_top_degLex_vec2])

private def ejemploGenero5Pairs : Finset (ℕ × ℕ) :=
  {(0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 2), (1, 3), (1, 4),
   (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (4, 0), (4, 1), (5, 0), (6, 0), (7, 0),
   (8, 0), (9, 0)}

private lemma mem_ejemploGenero5Pairs_iff {a b : ℕ} (ha : a < 10) (hb : b < 10) :
    (a, b) ∈ ejemploGenero5Pairs ↔
      ((a + 1) * (b + 1) + 1) / 2 ≤ 5 ∧ 5 ≤ (a + b) * (a + b + 1) / 2 + a := by
  have h : ∀ (u v : Fin 10),
      (u.val, v.val) ∈ ejemploGenero5Pairs ↔
        ((u.val + 1) * (v.val + 1) + 1) / 2 ≤ 5 ∧
          5 ≤ (u.val + v.val) * (u.val + v.val + 1) / 2 + u.val := by
    decide
  exact h ⟨a, ha⟩ ⟨b, hb⟩

/-- Example `ejemplogenero5`: explicit enumeration of `\mathcal{F}(5)` for `ℕ²` under `degLex`. -/
theorem example_ejemplogenero5 :
    frobeniusSetOfGenus ⊤ (MonomialOrder.degLex (σ := Fin 2)) 5 =
      {vec2 0 3, vec2 0 4, vec2 0 5, vec2 0 6, vec2 0 7, vec2 0 8, vec2 0 9,
       vec2 1 2, vec2 1 3, vec2 1 4, vec2 2 0, vec2 2 1, vec2 2 2, vec2 3 0,
       vec2 3 1, vec2 4 0, vec2 4 1, vec2 5 0, vec2 6 0, vec2 7 0, vec2 8 0,
       vec2 9 0} := by
  rw [prop_prosetF (hasFiniteInitialSegments_degLex ⊤) (by decide)]
  ext f
  rw [eq_vec2 f]
  have hmem_set : vec2 (f 0) (f 1) ∈ ({vec2 0 3, vec2 0 4, vec2 0 5, vec2 0 6, vec2 0 7,
      vec2 0 8, vec2 0 9, vec2 1 2, vec2 1 3, vec2 1 4, vec2 2 0, vec2 2 1, vec2 2 2,
      vec2 3 0, vec2 3 1, vec2 4 0, vec2 4 1, vec2 5 0, vec2 6 0, vec2 7 0, vec2 8 0,
      vec2 9 0} : Set (Fin 2 →₀ ℕ)) ↔ (f 0, f 1) ∈ ejemploGenero5Pairs := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, vec2_inj, ejemploGenero5Pairs,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  simp only [Set.mem_ofPred_eq, AddSubmonoid.mem_top, true_and]
  rw [ncard_coneBox_top, Fin.prod_univ_two, vec2_apply_zero, vec2_apply_one,
    frobeniusRank_top_degLex_vec2, hmem_set]
  constructor
  · rintro ⟨hlo, hhi⟩
    have hprod : (f 0 + 1) * (f 1 + 1) ≤ 10 := by omega
    have ha : f 0 < 10 := by
      have : f 0 + 1 ≤ (f 0 + 1) * (f 1 + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      omega
    have hb : f 1 < 10 := by
      have : f 1 + 1 ≤ (f 0 + 1) * (f 1 + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      omega
    exact (mem_ejemploGenero5Pairs_iff ha hb).mpr ⟨hlo, hhi⟩
  · intro hp
    have hbounds : ∀ q ∈ ejemploGenero5Pairs, q.1 < 10 ∧ q.2 < 10 := by decide
    obtain ⟨ha, hb⟩ := hbounds (f 0, f 1) hp
    exact (mem_ejemploGenero5Pairs_iff ha hb).mp hp

end SmallElementsAndFrobeniusSet

end Papers.arxiv_2409_06376
