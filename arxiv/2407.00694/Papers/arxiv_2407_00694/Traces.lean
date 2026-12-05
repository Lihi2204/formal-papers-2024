module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnaud Mary, "Enumeration of minimal
   transversals of hypergraphs of bounded VC-dimension", arXiv:2407.00694,
   https://arxiv.org/abs/2407.00694. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.Trace

/-!
# Hypergraph $k$-Traces, $k$-Compatibility, $k$-Extensions, and VC-Dimension

This module formalizes Section 2 of Arnaud Mary, *Enumeration of minimal
transversals of hypergraphs of bounded VC-dimension* (`arXiv:2407.00694`, 2026-01-30 revision):
trace pairs `(T, S)` with `T ⊆ S`, `$k$-traces`, trace realization `F ∩ S = T`, `$k$-compatibility`,
the `$k$-extension` operator `ext_k(H)`, trace invariance under `H.trace W`, preservation of
realized `$k$-traces` by `ext_k(H)`, and characterizations of shattering and `vcDim < k` via
`$k$-traces` together with preservation of `vcDim < k` under `ext_k(H)`.

## Main declarations

- `Papers.arxiv_2407_00694.IsTraceOn`, `Papers.arxiv_2407_00694.IsKTraceOn`,
  `Papers.arxiv_2407_00694.IsKTrace`, `Papers.arxiv_2407_00694.RealizesTrace`: trace pairs
  `(T, S)`, fixed-size `$k$-traces`, and set realization `F ∩ S = T`.
- `Papers.arxiv_2407_00694.kTracesSetOn`, `Papers.arxiv_2407_00694.kTracesSet`,
  `Papers.arxiv_2407_00694.kTracesOn`, `Papers.arxiv_2407_00694.kTraces`,
  `Papers.arxiv_2407_00694.allKTracesOn`, `Papers.arxiv_2407_00694.allKTraces`,
  `Papers.arxiv_2407_00694.card_allKTracesOn`, `Papers.arxiv_2407_00694.card_allKTraces`:
  realized `$k$-trace` families and ambient `$k$-trace` universes of cardinality
  `2 ^ k * (#W).choose k`.
- `Papers.arxiv_2407_00694.IsKCompatibleOn`, `Papers.arxiv_2407_00694.IsKCompatible`,
  `Papers.arxiv_2407_00694.kExtensionOn`, `Papers.arxiv_2407_00694.kExtension`,
  `Papers.arxiv_2407_00694.subset_kExtension`,
  `Papers.arxiv_2407_00694.trace_subset_kExtensionOn`,
  `Papers.arxiv_2407_00694.kTracesOn_trace`, `Papers.arxiv_2407_00694.kExtensionOn_trace`,
  `Papers.arxiv_2407_00694.kTracesOn_kExtensionOn`,
  `Papers.arxiv_2407_00694.kTraces_kExtension`: `$k$-compatibility`, `$k$-extensions`, trace
  invariance, and preservation of realized `$k$-traces`.
- `Papers.arxiv_2407_00694.shatters_iff_forall_mem_kTracesOn`,
  `Papers.arxiv_2407_00694.shatters_iff_forall_mem_kTraces`,
  `Papers.arxiv_2407_00694.vcDim_trace_lt_iff_forall_exists_notMem_kTracesOn`,
  `Papers.arxiv_2407_00694.vcDim_lt_iff_forall_exists_notMem_kTraces`,
  `Papers.arxiv_2407_00694.shatters_kExtensionOn_iff_of_card_eq`,
  `Papers.arxiv_2407_00694.shatters_kExtension_iff_of_card_eq`,
  `Papers.arxiv_2407_00694.vcDim_kExtensionOn_lt`,
  `Papers.arxiv_2407_00694.vcDim_kExtension_lt`: shattering and `vcDim < k` via `$k$-traces`
  and invariance of `vcDim < k` under `$k$-extension`.
- `Papers.arxiv_2407_00694.benchmarkFamilyFin3`,
  `Papers.arxiv_2407_00694.ssubset_kExtension_one_benchmarkFamilyFin3`: concrete Sperner family
  `{{0, 1}, {1, 2}}` on `Fin 3` witnessing strict inclusion `H ⊂ kExtension 1 H`.

## Source correspondence

From `vcdim4.tex` (`arXiv:2407.00694`, 2026-01-30 revision):

- Section 2 (`\label{sec:prelim}`, lines 181–202): `IsTraceOn`, `IsKTraceOn`, `IsKTrace`,
  `RealizesTrace`, `kTracesSetOn`, `kTracesSet`, `kTracesOn`, `kTraces`, `allKTracesOn`,
  `allKTraces`, `card_allKTracesOn`, `card_allKTraces`, `IsKCompatibleOn`, `IsKCompatible`,
  `kExtensionOn`, `kExtension`, `subset_kExtension`, `shatters_iff_forall_mem_kTraces`,
  `vcDim_lt_iff_forall_exists_notMem_kTraces`,
  `vcDim_lt_iff_forall_exists_notMem_kTraces_of_nonempty`.
- Section 2 (`\label{cor:sauer}`, lines 241–247): `kTracesOn_kExtensionOn`, `kTraces_kExtension`,
  `shatters_kExtensionOn_iff_of_card_eq`, `shatters_kExtension_iff_of_card_eq`,
  `vcDim_kExtensionOn_lt`, `vcDim_kExtension_lt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_00694

open Finset

/-! ### Trace pairs and `$k$-trace` predicates -/

section TracePredicates

variable {V : Type*}

/-- A pair `p = (T, S)` is a *trace on `W`* if `S ⊆ W` and `T ⊆ S`. -/
def IsTraceOn (W : Finset V) (p : Finset V × Finset V) : Prop := p.2 ⊆ W ∧ p.1 ⊆ p.2

theorem isTraceOn_def (W : Finset V) (p : Finset V × Finset V) :
    IsTraceOn W p = (p.2 ⊆ W ∧ p.1 ⊆ p.2) := rfl

@[simp, grind =] theorem isTraceOn_iff {W : Finset V} {p : Finset V × Finset V} :
    IsTraceOn W p ↔ p.2 ⊆ W ∧ p.1 ⊆ p.2 := Iff.rfl

/-- A pair `p = (T, S)` is a *`$k$-trace` on `W`* if `S ⊆ W`, `T ⊆ S`, and `#S = k`. -/
def IsKTraceOn (k : ℕ) (W : Finset V) (p : Finset V × Finset V) : Prop :=
  p.2 ⊆ W ∧ p.1 ⊆ p.2 ∧ #p.2 = k

theorem isKTraceOn_def (k : ℕ) (W : Finset V) (p : Finset V × Finset V) :
    IsKTraceOn k W p = (p.2 ⊆ W ∧ p.1 ⊆ p.2 ∧ #p.2 = k) := rfl

@[simp, grind =] theorem isKTraceOn_iff {k : ℕ} {W : Finset V} {p : Finset V × Finset V} :
    IsKTraceOn k W p ↔ p.2 ⊆ W ∧ p.1 ⊆ p.2 ∧ #p.2 = k := Iff.rfl

/-- A pair `p = (T, S)` is a *`$k$-trace`* if `T ⊆ S` and `#S = k`. -/
def IsKTrace (k : ℕ) (p : Finset V × Finset V) : Prop := p.1 ⊆ p.2 ∧ #p.2 = k

theorem isKTrace_def (k : ℕ) (p : Finset V × Finset V) :
    IsKTrace k p = (p.1 ⊆ p.2 ∧ #p.2 = k) := rfl

@[simp, grind =] theorem isKTrace_iff {k : ℕ} {p : Finset V × Finset V} :
    IsKTrace k p ↔ p.1 ⊆ p.2 ∧ #p.2 = k := Iff.rfl

end TracePredicates

/-! ### Trace realization and localized `$k$-traces` -/

section LocalizedKTraces

variable {V : Type*} [DecidableEq V]

/-- A finite set `F` *realizes* a pair `p = (T, S)` if `F ∩ S = T`. -/
def RealizesTrace (F : Finset V) (p : Finset V × Finset V) : Prop := F ∩ p.2 = p.1

theorem realizesTrace_def (F : Finset V) (p : Finset V × Finset V) :
    RealizesTrace F p = (F ∩ p.2 = p.1) := rfl

@[simp, grind =] theorem realizesTrace_iff {F : Finset V} {p : Finset V × Finset V} :
    RealizesTrace F p ↔ F ∩ p.2 = p.1 := Iff.rfl

/-- The set of `$k$-traces` on `W` realized by `F`: `{(F ∩ S, S) | S ⊆ W, #S = k}`. -/
def kTracesSetOn (k : ℕ) (W F : Finset V) : Finset (Finset V × Finset V) :=
  (W.powersetCard k).image fun S ↦ (F ∩ S, S)

theorem kTracesSetOn_def (k : ℕ) (W F : Finset V) :
    kTracesSetOn k W F = (W.powersetCard k).image fun S ↦ (F ∩ S, S) := rfl

@[simp, grind =] theorem mem_kTracesSetOn_iff {k : ℕ} {W F : Finset V} {p : Finset V × Finset V} :
    p ∈ kTracesSetOn k W F ↔ p.2 ⊆ W ∧ #p.2 = k ∧ F ∩ p.2 = p.1 := by
  rcases p with ⟨T, S⟩
  simp only [kTracesSetOn, mem_image, mem_powersetCard, Prod.mk.injEq]
  refine ⟨?_, fun ⟨hSW, hSk, hFS⟩ ↦ ⟨S, ⟨hSW, hSk⟩, hFS, rfl⟩⟩
  rintro ⟨S', ⟨hS'W, hS'k⟩, rfl, rfl⟩
  exact ⟨hS'W, hS'k, rfl⟩

@[simp] theorem card_kTracesSetOn (k : ℕ) (W F : Finset V) :
    #(kTracesSetOn k W F) = (#W).choose k := by
  rw [kTracesSetOn, card_image_of_injective _ (fun S₁ S₂ h ↦ (Prod.mk.inj h).2), card_powersetCard]

@[simp] theorem kTracesSetOn_inter_left (k : ℕ) (W F : Finset V) :
    kTracesSetOn k W (W ∩ F) = kTracesSetOn k W F := by
  ext p
  simp only [mem_kTracesSetOn_iff]
  refine and_congr_right fun hpW ↦ and_congr_right fun _ ↦ ?_
  rw [inter_comm W F, inter_assoc, inter_eq_right.2 hpW]

/-- The set of `$k$-traces` on `W` realized by at least one member of a set family `H`. -/
def kTracesOn (k : ℕ) (W : Finset V) (H : Finset (Finset V)) : Finset (Finset V × Finset V) :=
  H.biUnion (kTracesSetOn k W)

theorem kTracesOn_def (k : ℕ) (W : Finset V) (H : Finset (Finset V)) :
    kTracesOn k W H = H.biUnion (kTracesSetOn k W) := rfl

@[simp, grind =] theorem mem_kTracesOn_iff {k : ℕ} {W : Finset V} {H : Finset (Finset V)}
    {p : Finset V × Finset V} :
    p ∈ kTracesOn k W H ↔ p.2 ⊆ W ∧ #p.2 = k ∧ ∃ F ∈ H, F ∩ p.2 = p.1 := by
  simp only [kTracesOn, mem_biUnion, mem_kTracesSetOn_iff]
  exact ⟨fun ⟨F, hF, hpW, hpk, hFp⟩ ↦ ⟨hpW, hpk, F, hF, hFp⟩,
    fun ⟨hpW, hpk, F, hF, hFp⟩ ↦ ⟨F, hF, hpW, hpk, hFp⟩⟩

/-- Monotonicity of `kTracesOn` in the set family `H`. -/
@[gcongr] theorem kTracesOn_mono {k : ℕ} {W : Finset V} {H₁ H₂ : Finset (Finset V)} (h : H₁ ⊆ H₂) :
    kTracesOn k W H₁ ⊆ kTracesOn k W H₂ :=
  biUnion_subset_biUnion_of_subset_left _ h

/-- Tracing `H` onto `W` preserves its realized `$k$-traces` on `W`. -/
@[simp] theorem kTracesOn_trace (k : ℕ) (W : Finset V) (H : Finset (Finset V)) :
    kTracesOn k W (H.trace W) = kTracesOn k W H := by
  ext p
  simp only [mem_kTracesOn_iff, mem_trace]
  refine and_congr_right fun hpW ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨_, ⟨F, hF, rfl⟩, hFp⟩
    rw [inter_comm W F, inter_assoc, inter_eq_right.2 hpW] at hFp
    exact ⟨F, hF, hFp⟩
  · rintro ⟨F, hF, hFp⟩
    refine ⟨W ∩ F, ⟨F, hF, rfl⟩, ?_⟩
    rwa [inter_comm W F, inter_assoc, inter_eq_right.2 hpW]

/-- The finite set of all `$k$-traces` on `W`: all `(T, S)` with `S ⊆ W`, `#S = k`, and `T ⊆ S`. -/
def allKTracesOn (k : ℕ) (W : Finset V) : Finset (Finset V × Finset V) :=
  (W.powersetCard k).biUnion fun S ↦ S.powerset.image fun T ↦ (T, S)

theorem allKTracesOn_def (k : ℕ) (W : Finset V) :
    allKTracesOn k W = (W.powersetCard k).biUnion fun S ↦ S.powerset.image fun T ↦ (T, S) := rfl

@[simp, grind =] theorem mem_allKTracesOn_iff {k : ℕ} {W : Finset V} {p : Finset V × Finset V} :
    p ∈ allKTracesOn k W ↔ p.2 ⊆ W ∧ p.1 ⊆ p.2 ∧ #p.2 = k := by
  rcases p with ⟨T, S⟩
  simp only [allKTracesOn, mem_biUnion, mem_powersetCard, mem_image, mem_powerset, Prod.mk.injEq]
  refine ⟨?_, fun ⟨hSW, hTS, hSk⟩ ↦ ⟨S, ⟨hSW, hSk⟩, T, hTS, rfl, rfl⟩⟩
  rintro ⟨S', ⟨hS'W, hS'k⟩, T', hT'S', rfl, rfl⟩
  exact ⟨hS'W, hT'S', hS'k⟩

/-- Every `$k$-trace` realized on `W` by `H` belongs to `allKTracesOn k W`. -/
theorem kTracesOn_subset_allKTracesOn (k : ℕ) (W : Finset V) (H : Finset (Finset V)) :
    kTracesOn k W H ⊆ allKTracesOn k W := by
  refine biUnion_subset.2 fun F _ _ hp ↦ ?_
  obtain ⟨hpW, hpk, hFp⟩ := mem_kTracesSetOn_iff.1 hp
  exact mem_allKTracesOn_iff.2 ⟨hpW, hFp ▸ inter_subset_right, hpk⟩

/-- Exact cardinality of `allKTracesOn k W`: `2 ^ k * (#W).choose k`. -/
theorem card_allKTracesOn (k : ℕ) (W : Finset V) :
    #(allKTracesOn k W) = 2 ^ k * (#W).choose k := by
  rw [allKTracesOn, card_biUnion]
  · have hcongr : ∀ S ∈ W.powersetCard k,
        #(S.powerset.image fun T ↦ (T, S)) = 2 ^ k := fun S hS ↦ by
      rw [card_image_of_injective _ (fun T₁ T₂ h ↦ (Prod.mk.inj h).1),
        card_powerset, (mem_powersetCard.1 hS).2]
    rw [sum_congr rfl hcongr, sum_const, card_powersetCard, Nat.nsmul_eq_mul, mul_comm]
  · intro S₁ _ S₂ _ hne
    refine disjoint_left.2 fun p hp₁ hp₂ ↦ hne ?_
    obtain ⟨_, _, h₁⟩ := mem_image.1 hp₁
    obtain ⟨_, _, h₂⟩ := mem_image.1 hp₂
    exact (congrArg Prod.snd h₁).trans (congrArg Prod.snd h₂).symm

end LocalizedKTraces

/-! ### Ambient `$k$-traces` on a finite ground type -/

section AmbientKTraces

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The set of `$k$-traces` on `V` realized by `F`: `{(F ∩ S, S) | #S = k}`. -/
def kTracesSet (k : ℕ) (F : Finset V) : Finset (Finset V × Finset V) := kTracesSetOn k univ F

theorem kTracesSet_def (k : ℕ) (F : Finset V) : kTracesSet k F = kTracesSetOn k univ F := rfl

@[simp, grind =] theorem mem_kTracesSet_iff {k : ℕ} {F : Finset V} {p : Finset V × Finset V} :
    p ∈ kTracesSet k F ↔ #p.2 = k ∧ F ∩ p.2 = p.1 := by simp [kTracesSet]

@[simp] theorem card_kTracesSet (k : ℕ) (F : Finset V) :
    #(kTracesSet k F) = (Fintype.card V).choose k := by
  rw [kTracesSet, card_kTracesSetOn, card_univ]

/-- The set of `$k$-traces` on `V` realized by at least one hyperedge `F ∈ H`. -/
def kTraces (k : ℕ) (H : Finset (Finset V)) : Finset (Finset V × Finset V) := kTracesOn k univ H

theorem kTraces_def (k : ℕ) (H : Finset (Finset V)) : kTraces k H = kTracesOn k univ H := rfl

@[simp, grind =] theorem mem_kTraces_iff {k : ℕ} {H : Finset (Finset V)}
    {p : Finset V × Finset V} :
    p ∈ kTraces k H ↔ #p.2 = k ∧ ∃ F ∈ H, F ∩ p.2 = p.1 := by simp [kTraces]

/-- Monotonicity of `kTraces` in the set family `H`. -/
@[gcongr] theorem kTraces_mono {k : ℕ} {H₁ H₂ : Finset (Finset V)} (h : H₁ ⊆ H₂) :
    kTraces k H₁ ⊆ kTraces k H₂ := kTracesOn_mono h

/-- The finite set of all `$k$-traces` `(T, S)` on `V` (`T ⊆ S` and `#S = k`). -/
def allKTraces (k : ℕ) : Finset (Finset V × Finset V) := allKTracesOn k univ

theorem allKTraces_def (k : ℕ) : allKTraces (V := V) k = allKTracesOn k univ := rfl

@[simp, grind =] theorem mem_allKTraces_iff {k : ℕ} {p : Finset V × Finset V} :
    p ∈ allKTraces k ↔ p.1 ⊆ p.2 ∧ #p.2 = k := by simp [allKTraces]

/-- Every `$k$-trace` realized by `H` belongs to `allKTraces k`. -/
theorem kTraces_subset_allKTraces (k : ℕ) (H : Finset (Finset V)) :
    kTraces k H ⊆ allKTraces k := kTracesOn_subset_allKTracesOn k univ H

/-- Exact cardinality of `allKTraces k`: `2 ^ k * (Fintype.card V).choose k`. -/
theorem card_allKTraces (k : ℕ) :
    #(allKTraces (V := V) k) = 2 ^ k * (Fintype.card V).choose k := by
  rw [allKTraces, card_allKTracesOn, card_univ]

end AmbientKTraces

/-! ### `$k$-compatibility` and `$k$-extensions` -/

section LocalizedKExtensions

variable {V : Type*} [DecidableEq V]

/-- A subset `E` is *`$k$-compatible` on `W`* with `H` if `E ⊆ W` and
`kTracesSetOn k W E ⊆ kTracesOn k W H`. -/
def IsKCompatibleOn (k : ℕ) (W : Finset V) (H : Finset (Finset V)) (E : Finset V) : Prop :=
  E ⊆ W ∧ kTracesSetOn k W E ⊆ kTracesOn k W H

theorem isKCompatibleOn_def (k : ℕ) (W : Finset V) (H : Finset (Finset V)) (E : Finset V) :
    IsKCompatibleOn k W H E = (E ⊆ W ∧ kTracesSetOn k W E ⊆ kTracesOn k W H) := rfl

@[grind =] theorem isKCompatibleOn_iff {k : ℕ} {W : Finset V} {H : Finset (Finset V)}
    {E : Finset V} :
    IsKCompatibleOn k W H E ↔ E ⊆ W ∧ kTracesSetOn k W E ⊆ kTracesOn k W H := Iff.rfl

/-- Elementwise characterization of `IsKCompatibleOn`: `E ⊆ W` and on every `$k$-subset` `S ⊆ W`,
`E` agrees on `S` with some hyperedge `F ∈ H`. -/
theorem isKCompatibleOn_iff_forall {k : ℕ} {W : Finset V} {H : Finset (Finset V)} {E : Finset V} :
    IsKCompatibleOn k W H E ↔ E ⊆ W ∧ ∀ S ⊆ W, #S = k → ∃ F ∈ H, E ∩ S = F ∩ S := by
  rw [IsKCompatibleOn]
  refine and_congr_right fun _ ↦ ⟨fun hsub S hSW hSk ↦ ?_, fun hall p hp ↦ ?_⟩
  · have hmem : (E ∩ S, S) ∈ kTracesOn k W H := hsub (mem_kTracesSetOn_iff.2 ⟨hSW, hSk, rfl⟩)
    obtain ⟨_, _, F, hF, hFS⟩ := mem_kTracesOn_iff.1 hmem
    exact ⟨F, hF, hFS.symm⟩
  · obtain ⟨hpW, hpk, hEp⟩ := mem_kTracesSetOn_iff.1 hp
    obtain ⟨F, hF, hEF⟩ := hall p.2 hpW hpk
    exact mem_kTracesOn_iff.2 ⟨hpW, hpk, F, hF, hEF.symm.trans hEp⟩

/-- The localized *`$k$-extension`* of `H` on `W`: all subsets `E ⊆ W` whose `$k$-traces` on `W`
are contained in `kTracesOn k W H`. -/
def kExtensionOn (k : ℕ) (W : Finset V) (H : Finset (Finset V)) : Finset (Finset V) :=
  {E ∈ W.powerset | kTracesSetOn k W E ⊆ kTracesOn k W H}

theorem kExtensionOn_def (k : ℕ) (W : Finset V) (H : Finset (Finset V)) :
    kExtensionOn k W H = {E ∈ W.powerset | kTracesSetOn k W E ⊆ kTracesOn k W H} := rfl

@[simp, grind =] theorem mem_kExtensionOn_iff {k : ℕ} {W : Finset V} {H : Finset (Finset V)}
    {E : Finset V} :
    E ∈ kExtensionOn k W H ↔ E ⊆ W ∧ kTracesSetOn k W E ⊆ kTracesOn k W H := by
  rw [kExtensionOn, mem_filter, mem_powerset]

/-- Quantifier characterization of membership in `kExtensionOn k W H`. -/
theorem mem_kExtensionOn_iff_forall {k : ℕ} {W : Finset V} {H : Finset (Finset V)}
    {E : Finset V} :
    E ∈ kExtensionOn k W H ↔ E ⊆ W ∧ ∀ S ⊆ W, #S = k → ∃ F ∈ H, E ∩ S = F ∩ S := by
  rw [mem_kExtensionOn_iff, ← IsKCompatibleOn, isKCompatibleOn_iff_forall]

/-- Every member of `kExtensionOn k W H` is a subset of `W`. -/
theorem subset_of_mem_kExtensionOn {k : ℕ} {W : Finset V} {H : Finset (Finset V)}
    {E : Finset V} (hE : E ∈ kExtensionOn k W H) : E ⊆ W :=
  (mem_kExtensionOn_iff.1 hE).1

/-- Tracing `kExtensionOn k W H` onto `W` leaves it unchanged. -/
@[simp] theorem trace_kExtensionOn_self (k : ℕ) (W : Finset V) (H : Finset (Finset V)) :
    (kExtensionOn k W H).trace W = kExtensionOn k W H := by
  ext E
  simp only [mem_trace]
  refine ⟨?_, fun hE ↦ ⟨E, hE, inter_eq_right.2 (mem_kExtensionOn_iff.1 hE).1⟩⟩
  rintro ⟨E', hE', rfl⟩
  rwa [inter_eq_right.2 (mem_kExtensionOn_iff.1 hE').1]

/-- The trace `H.trace W` is contained in `kExtensionOn k W H`. -/
theorem trace_subset_kExtensionOn (k : ℕ) (W : Finset V) (H : Finset (Finset V)) :
    H.trace W ⊆ kExtensionOn k W H := by
  intro E hE
  obtain ⟨F, hF, rfl⟩ := mem_trace.1 hE
  refine mem_kExtensionOn_iff.2 ⟨inter_subset_left, ?_⟩
  rw [kTracesSetOn_inter_left]
  exact subset_biUnion_of_mem (kTracesSetOn k W) hF

/-- Monotonicity of `kExtensionOn` in the set family `H`. -/
@[gcongr] theorem kExtensionOn_mono {k : ℕ} {W : Finset V} {H₁ H₂ : Finset (Finset V)}
    (h : H₁ ⊆ H₂) : kExtensionOn k W H₁ ⊆ kExtensionOn k W H₂ := fun _ hE ↦
  mem_kExtensionOn_iff.2 ⟨(mem_kExtensionOn_iff.1 hE).1,
    (mem_kExtensionOn_iff.1 hE).2.trans (kTracesOn_mono h)⟩

/-- Tracing `H` onto `W` before taking `kExtensionOn k W` leaves the extension unchanged. -/
@[simp] theorem kExtensionOn_trace (k : ℕ) (W : Finset V) (H : Finset (Finset V)) :
    kExtensionOn k W (H.trace W) = kExtensionOn k W H := by
  ext E; simp [kTracesOn_trace]

/-- `kExtensionOn k W H` realizes the exact same `$k$-traces` on `W` as `H`. -/
@[simp] theorem kTracesOn_kExtensionOn (k : ℕ) (W : Finset V) (H : Finset (Finset V)) :
    kTracesOn k W (kExtensionOn k W H) = kTracesOn k W H := by
  apply Subset.antisymm (biUnion_subset.2 fun E hE ↦ (mem_kExtensionOn_iff.1 hE).2)
  calc
    kTracesOn k W H = kTracesOn k W (H.trace W) := (kTracesOn_trace k W H).symm
    _ ⊆ kTracesOn k W (kExtensionOn k W H) := kTracesOn_mono (trace_subset_kExtensionOn k W H)

/-- When `#W < k`, every subset of `W` is vacuously `$k$-compatible` on `W`, so
`kExtensionOn k W H = W.powerset`. -/
theorem kExtensionOn_eq_powerset_of_card_lt {k : ℕ} {W : Finset V} (h : #W < k)
    (H : Finset (Finset V)) : kExtensionOn k W H = W.powerset := by
  ext E; simp [kTracesSetOn, powersetCard_eq_empty.2 h]

end LocalizedKExtensions

section AmbientKExtensions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A subset `E` of `V` is *`$k$-compatible`* with `H` if `kTracesSet k E ⊆ kTraces k H`. -/
def IsKCompatible (k : ℕ) (H : Finset (Finset V)) (E : Finset V) : Prop :=
  kTracesSet k E ⊆ kTraces k H

theorem isKCompatible_def (k : ℕ) (H : Finset (Finset V)) (E : Finset V) :
    IsKCompatible k H E = (kTracesSet k E ⊆ kTraces k H) := rfl

@[grind =] theorem isKCompatible_iff {k : ℕ} {H : Finset (Finset V)} {E : Finset V} :
    IsKCompatible k H E ↔ kTracesSet k E ⊆ kTraces k H := Iff.rfl

/-- Quantifier characterization of `IsKCompatible`: on every `$k$-subset` `S` of `V`, `E` agrees
on `S` with some hyperedge `F ∈ H`. -/
theorem isKCompatible_iff_forall {k : ℕ} {H : Finset (Finset V)} {E : Finset V} :
    IsKCompatible k H E ↔ ∀ S : Finset V, #S = k → ∃ F ∈ H, E ∩ S = F ∩ S := by
  have huniv : IsKCompatible k H E ↔ IsKCompatibleOn k univ H E := by
    simp [IsKCompatibleOn, IsKCompatible, kTracesSet, kTraces]
  rw [huniv, isKCompatibleOn_iff_forall]
  simp

/-- The *`$k$-extension`* `kExtension k H` of `H`: all subsets `E` of `V` that are `$k$-compatible`
with `H`. -/
def kExtension (k : ℕ) (H : Finset (Finset V)) : Finset (Finset V) := kExtensionOn k univ H

theorem kExtension_def (k : ℕ) (H : Finset (Finset V)) :
    kExtension k H = kExtensionOn k univ H := rfl

@[simp, grind =] theorem mem_kExtension_iff {k : ℕ} {H : Finset (Finset V)} {E : Finset V} :
    E ∈ kExtension k H ↔ kTracesSet k E ⊆ kTraces k H := by
  simp [kExtension, kTracesSet, kTraces]

/-- Quantifier characterization of membership in `kExtension k H`. -/
theorem mem_kExtension_iff_forall {k : ℕ} {H : Finset (Finset V)} {E : Finset V} :
    E ∈ kExtension k H ↔ ∀ S : Finset V, #S = k → ∃ F ∈ H, E ∩ S = F ∩ S := by
  rw [mem_kExtension_iff, ← IsKCompatible, isKCompatible_iff_forall]

/-- Every hypergraph `H` is contained in its `$k$-extension` `kExtension k H`. -/
theorem subset_kExtension (k : ℕ) (H : Finset (Finset V)) : H ⊆ kExtension k H := fun _ hF ↦
  mem_kExtension_iff.2 (subset_biUnion_of_mem (kTracesSetOn k univ) hF)

/-- Monotonicity of `kExtension` in `H`. -/
@[gcongr] theorem kExtension_mono {k : ℕ} {H₁ H₂ : Finset (Finset V)} (h : H₁ ⊆ H₂) :
    kExtension k H₁ ⊆ kExtension k H₂ := kExtensionOn_mono h

/-- `kExtension k H` realizes the exact same `$k$-traces` as `H`. -/
@[simp] theorem kTraces_kExtension (k : ℕ) (H : Finset (Finset V)) :
    kTraces k (kExtension k H) = kTraces k H := kTracesOn_kExtensionOn k univ H

end AmbientKExtensions

/-! ### Shattering and VC-dimension via `$k$-traces` -/

section TraceShattering

section LocalizedShattering

variable {V : Type*} [DecidableEq V]

/-- For `U ⊆ W`, `H` shatters `U` iff `(U', U) ∈ kTracesOn #U W H` for every `U' ⊆ U`. -/
theorem shatters_iff_forall_mem_kTracesOn {W U : Finset V} {H : Finset (Finset V)}
    (hUW : U ⊆ W) : H.Shatters U ↔ ∀ U' ⊆ U, (U', U) ∈ kTracesOn #U W H := by
  refine forall₂_congr fun U' _ ↦ ?_
  rw [mem_kTracesOn_iff]
  simp only [hUW, true_and, inter_comm _ U]

/-- For `1 ≤ k`, `(H.trace W).vcDim < k` iff every `$k$-subset` `S ⊆ W` admits `T ⊆ S` with
`(T, S) ∉ kTracesOn k W H`. -/
theorem vcDim_trace_lt_iff_forall_exists_notMem_kTracesOn {W : Finset V} {H : Finset (Finset V)}
    {k : ℕ} (hk : 1 ≤ k) :
    (H.trace W).vcDim < k ↔ ∀ S ⊆ W, #S = k → ∃ T ⊆ S, (T, S) ∉ kTracesOn k W H := by
  rw [vcDim, Finset.sup_lt_iff (Nat.pos_of_ne_zero (by omega))]
  constructor
  · intro hlt S hSW hSk
    have hnot : ¬ H.Shatters S := fun hsh ↦
      (hlt S (mem_shatterer.2 (shatters_trace_iff.2 ⟨hSW, hsh⟩))).ne hSk
    rw [shatters_iff_forall_mem_kTracesOn hSW, hSk] at hnot
    push Not at hnot
    exact hnot
  · intro hall U hU
    obtain ⟨hUW, hUsh⟩ := shatters_trace_iff.1 (mem_shatterer.1 hU)
    by_contra hge
    push Not at hge
    obtain ⟨S, hSU, hSk⟩ := exists_subset_card_eq hge
    obtain ⟨T, hTS, hTnot⟩ := hall S (hSU.trans hUW) hSk
    have hSsh : H.Shatters S := hUsh.mono_right hSU
    rw [shatters_iff_forall_mem_kTracesOn (hSU.trans hUW), hSk] at hSsh
    exact hTnot (hSsh T hTS)

/-- For `S ⊆ W` of size `k`, `kExtensionOn k W H` shatters `S` iff `H` shatters `S`. -/
theorem shatters_kExtensionOn_iff_of_card_eq {k : ℕ} {W S : Finset V} {H : Finset (Finset V)}
    (hSW : S ⊆ W) (hS : #S = k) : (kExtensionOn k W H).Shatters S ↔ H.Shatters S := by
  rw [shatters_iff_forall_mem_kTracesOn hSW, shatters_iff_forall_mem_kTracesOn hSW, hS,
    kTracesOn_kExtensionOn]

/-- If `(H.trace W).vcDim < k`, then `(kExtensionOn k W H).vcDim < k`. -/
theorem vcDim_kExtensionOn_lt {k : ℕ} {W : Finset V} {H : Finset (Finset V)}
    (h : (H.trace W).vcDim < k) : (kExtensionOn k W H).vcDim < k := by
  rw [vcDim, Finset.sup_lt_iff ((Nat.zero_le _).trans_lt h)]
  intro U hU
  have hUsh : (kExtensionOn k W H).Shatters U := mem_shatterer.1 hU
  obtain ⟨E, hE, hUE⟩ := hUsh.exists_superset
  have hUW : U ⊆ W := hUE.trans (mem_kExtensionOn_iff.1 hE).1
  by_contra hge
  push Not at hge
  obtain ⟨S, hSU, hSk⟩ := exists_subset_card_eq hge
  have hSW : S ⊆ W := hSU.trans hUW
  have hSsh : H.Shatters S :=
    (shatters_kExtensionOn_iff_of_card_eq hSW hSk).1 (hUsh.mono_right hSU)
  have htr : (H.trace W).Shatters S := shatters_trace_iff.2 ⟨hSW, hSsh⟩
  exact absurd (hSk ▸ htr.card_le_vcDim) (not_le_of_gt h)

end LocalizedShattering

section AmbientShattering

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `H` shatters `U` if and only if `(U', U) ∈ kTraces #U H` for every `U' ⊆ U`. -/
theorem shatters_iff_forall_mem_kTraces {U : Finset V} {H : Finset (Finset V)} :
    H.Shatters U ↔ ∀ U' ⊆ U, (U', U) ∈ kTraces #U H :=
  shatters_iff_forall_mem_kTracesOn (subset_univ U)

/-- For `1 ≤ k`, `H.vcDim < k` iff every `$k$-subset` `S` of `V` contains `T ⊆ S` with
`(T, S) ∉ kTraces k H`. -/
theorem vcDim_lt_iff_forall_exists_notMem_kTraces {H : Finset (Finset V)} {k : ℕ} (hk : 1 ≤ k) :
    H.vcDim < k ↔ ∀ S : Finset V, #S = k → ∃ T ⊆ S, (T, S) ∉ kTraces k H := by
  simpa only [trace_univ, subset_univ, forall_true_left, kTraces] using
    vcDim_trace_lt_iff_forall_exists_notMem_kTracesOn (W := (univ : Finset V)) (H := H) hk

/-- For any nonempty `H` and any `k : ℕ` (including `k = 0`), `H.vcDim < k` iff every `$k$-subset`
`S` of `V` contains `T ⊆ S` with `(T, S) ∉ kTraces k H`. -/
theorem vcDim_lt_iff_forall_exists_notMem_kTraces_of_nonempty {H : Finset (Finset V)}
    (hH : H.Nonempty) {k : ℕ} :
    H.vcDim < k ↔ ∀ S : Finset V, #S = k → ∃ T ⊆ S, (T, S) ∉ kTraces k H := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Nat.not_lt_zero, false_iff, not_forall]
    obtain ⟨F, hF⟩ := hH
    refine ⟨∅, card_empty, fun ⟨T, hT, hnot⟩ ↦ hnot ?_⟩
    rw [subset_empty.1 hT]
    exact mem_kTraces_iff.2 ⟨card_empty, F, hF, inter_empty F⟩
  · exact vcDim_lt_iff_forall_exists_notMem_kTraces hk

/-- A `$k$-subset` `S` of `V` is shattered in `kExtension k H` iff it is shattered in `H`. -/
theorem shatters_kExtension_iff_of_card_eq {k : ℕ} {S : Finset V} {H : Finset (Finset V)}
    (hS : #S = k) : (kExtension k H).Shatters S ↔ H.Shatters S :=
  shatters_kExtensionOn_iff_of_card_eq (subset_univ S) hS

/-- If `H.vcDim < k`, then `(kExtension k H).vcDim < k`. -/
theorem vcDim_kExtension_lt {k : ℕ} {H : Finset (Finset V)} (h : H.vcDim < k) :
    (kExtension k H).vcDim < k :=
  vcDim_kExtensionOn_lt (by rwa [trace_univ])

end AmbientShattering

end TraceShattering

/-! ### Concrete benchmark witnesses on `Fin 3` -/

section BenchmarkWitnesses

/-- Concrete two-edge Sperner hypergraph `{{0, 1}, {1, 2}}` on `Fin 3` separating `H` from its
`$1$-extension` `kExtension 1 H`. -/
def benchmarkFamilyFin3 : Finset (Finset (Fin 3)) := {{0, 1}, {1, 2}}

theorem benchmarkFamilyFin3_def :
    benchmarkFamilyFin3 = ({{0, 1}, {1, 2}} : Finset (Finset (Fin 3))) := rfl

/-- Explicit evaluation of `kExtension 1 benchmarkFamilyFin3`: all subsets containing `1`. -/
theorem kExtension_one_benchmarkFamilyFin3 :
    kExtension 1 benchmarkFamilyFin3 = {{1}, {0, 1}, {1, 2}, {0, 1, 2}} := by decide

/-- Strict inclusion `H ⊂ kExtension 1 H` witnessed on `benchmarkFamilyFin3` (`Fin 3`). -/
theorem ssubset_kExtension_one_benchmarkFamilyFin3 :
    benchmarkFamilyFin3 ⊂ kExtension 1 benchmarkFamilyFin3 := by decide

end BenchmarkWitnesses

end Papers.arxiv_2407_00694
