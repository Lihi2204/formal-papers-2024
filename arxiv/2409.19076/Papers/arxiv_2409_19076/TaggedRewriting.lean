module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xabier García-Martínez, Andrea Montoli,
   Diana Rodelo, Tim Van der Linden, "A comparison between weakly protomodular and protomodular
   objects in unital categories", arXiv:2409.19076, https://arxiv.org/abs/2409.19076. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19076.Coproduct

/-!
# Tagged Coproduct Term Rewriting and Generator Tracing (`arXiv:2409.19076`, §2)

Syntactic tagging and rewrite-step lifting for `CoprodLPMTerm X`, tracing the unique surviving
occurrence of the adjoined generator `gen` across any reduction sequence `W →* .gen` in the proof
of `Theorem \label{T:wprot}` (`arXiv:2409.19076`, L284–289).

## Main declarations

- `Papers.arxiv_2409_19076.substGen`, `Papers.arxiv_2409_19076.step_substGen`: uniform
  substitution of a coproduct term for every occurrence of `.gen`.
- `Papers.arxiv_2409_19076.numGen_le_of_step`,
  `Papers.arxiv_2409_19076.numGen_le_of_reflTransGen`,
  `Papers.arxiv_2409_19076.numGen_eq_one_of_step`,
  `Papers.arxiv_2409_19076.numGen_eq_one_of_reflTransGen`: monotonicity and preservation of
  generator counts along reductions.
- `Papers.arxiv_2409_19076.TagCoprodTerm`: coproduct terms with `ℕ`-tagged generator leaves,
  together with erasure (`TagCoprodTerm.erase`), tag lists (`TagCoprodTerm.tags`), selective
  replacement (`TagCoprodTerm.substTag`), and evaluation/generator-count lemmas.
- `Papers.arxiv_2409_19076.exists_tag_reflTransGen_gen`: lifts a reduction `W →* .gen` to a
  nodup-tagged term `T₀` with a distinguished tag `k₀` such that replacing all tags `k ≠ k₀` by
  `embedX x` still reduces to `.gen`.

## Source correspondence

`Weakly_protomodular.tex` (`arXiv:2409.19076`):
- Proof of `\label{T:wprot}` (L284–289), occurrence-tracing reduction step:
  `substGen`, `TagCoprodTerm`, `exists_tag_reflTransGen_gen`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_19076

open scoped _root_.Papers.arxiv_2409_19076.LPMHom

universe u

section TaggedRewriting

variable {X : Type u} [LeftPseudocancellativeMagma X]

/-- Substitutes a fixed coproduct term `s` for every occurrence of `.gen` in a
`CoprodLPMTerm X`. -/
@[expose] def substGen (s : CoprodLPMTerm X) : CoprodLPMTerm X → CoprodLPMTerm X
  | .one => .one
  | .gen => s
  | .ofX a => .ofX a
  | .mul u v => .mul (substGen s u) (substGen s v)
  | .ldiv u v => .ldiv (substGen s u) (substGen s v)

/-- Substituting for `.gen` in `.one` yields `.one`. -/
@[simp] theorem substGen_one (s : CoprodLPMTerm X) : substGen s .one = .one := rfl

/-- Substituting `s` for `.gen` in `.gen` yields `s`. -/
@[simp] theorem substGen_gen (s : CoprodLPMTerm X) : substGen s .gen = s := rfl

/-- Substituting for `.gen` in `.ofX a` yields `.ofX a`. -/
@[simp] theorem substGen_ofX (s : CoprodLPMTerm X) (a : {x : X // x ≠ 1}) :
    substGen s (.ofX a) = .ofX a := rfl

/-- Substituting for `.gen` distributes over `.mul`. -/
@[simp] theorem substGen_mul (s u v : CoprodLPMTerm X) :
    substGen s (.mul u v) = .mul (substGen s u) (substGen s v) := rfl

/-- Substituting for `.gen` distributes over `.ldiv`. -/
@[simp] theorem substGen_ldiv (s u v : CoprodLPMTerm X) :
    substGen s (.ldiv u v) = .ldiv (substGen s u) (substGen s v) := rfl

/-- Substituting for `.gen` fixes `CoprodLPMTerm.embedX y`. -/
@[simp] theorem substGen_embedX (s : CoprodLPMTerm X) (y : X) :
    substGen s (CoprodLPMTerm.embedX y) = CoprodLPMTerm.embedX y := by
  by_cases hy : y = 1
  · subst hy; simp only [CoprodLPMTerm.embedX_one, substGen_one]
  · simp only [CoprodLPMTerm.embedX_of_ne hy, substGen_ofX]

/-- One-step rewriting is preserved under substituting `s` for every `.gen`. -/
theorem step_substGen (s : CoprodLPMTerm X) {u u' : CoprodLPMTerm X}
    (h : CoprodLPMTerm.Step u u') : CoprodLPMTerm.Step (substGen s u) (substGen s u') := by
  induction h with
  | mul_ldiv u v => exact .mul_ldiv _ _
  | one_mul u => exact .one_mul _
  | mul_one u => exact .mul_one _
  | one_ldiv v => exact .one_ldiv _
  | ofX_mul a b => simpa only [substGen_mul, substGen_ofX, substGen_embedX] using
      CoprodLPMTerm.Step.ofX_mul a b
  | ofX_ldiv a b => simpa only [substGen_ldiv, substGen_ofX, substGen_embedX] using
      CoprodLPMTerm.Step.ofX_ldiv a b
  | ofX_ldiv_one a =>
    simpa only [substGen_ldiv, substGen_ofX, substGen_one, substGen_embedX] using
      CoprodLPMTerm.Step.ofX_ldiv_one a
  | mul_left v _ ih => exact .mul_left _ ih
  | mul_right u _ ih => exact .mul_right _ ih
  | ldiv_left v _ ih => exact .ldiv_left _ ih
  | ldiv_right u _ ih => exact .ldiv_right _ ih

/-- One-step rewriting never increases the number of `.gen` leaves. -/
theorem numGen_le_of_step {u u' : CoprodLPMTerm X} (h : CoprodLPMTerm.Step u u') :
    u'.numGen ≤ u.numGen := by
  induction h <;> simp only [CoprodLPMTerm.numGen_one, CoprodLPMTerm.numGen_ofX,
    CoprodLPMTerm.numGen_embedX, CoprodLPMTerm.numGen_mul, CoprodLPMTerm.numGen_ldiv] <;> omega

/-- Multi-step rewriting never increases the number of `.gen` leaves. -/
theorem numGen_le_of_reflTransGen {u u' : CoprodLPMTerm X}
    (h : Relation.ReflTransGen CoprodLPMTerm.Step u u') : u'.numGen ≤ u.numGen := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => exact (numGen_le_of_step hs).trans ih

/-- One-step rewriting preserves `numGen = 1`. -/
theorem numGen_eq_one_of_step {u u' : CoprodLPMTerm X} (h : CoprodLPMTerm.Step u u')
    (h1 : u.numGen = 1) : u'.numGen = 1 := by
  induction h with
  | mul_ldiv => simp only [CoprodLPMTerm.numGen_mul, CoprodLPMTerm.numGen_ldiv] at h1; omega
  | one_mul | mul_one =>
    simp only [CoprodLPMTerm.numGen_mul, CoprodLPMTerm.numGen_one] at h1; omega
  | one_ldiv => simp only [CoprodLPMTerm.numGen_ldiv, CoprodLPMTerm.numGen_one] at h1; omega
  | ofX_mul => simp only [CoprodLPMTerm.numGen_mul, CoprodLPMTerm.numGen_ofX] at h1; omega
  | ofX_ldiv => simp only [CoprodLPMTerm.numGen_ldiv, CoprodLPMTerm.numGen_ofX] at h1; omega
  | ofX_ldiv_one =>
    simp only [CoprodLPMTerm.numGen_ldiv, CoprodLPMTerm.numGen_ofX,
      CoprodLPMTerm.numGen_one] at h1
    omega
  | mul_left _ hs _ | mul_right _ hs _ =>
    have := numGen_le_of_step hs; simp only [CoprodLPMTerm.numGen_mul] at h1 ⊢; omega
  | ldiv_left _ hs _ | ldiv_right _ hs _ =>
    have := numGen_le_of_step hs; simp only [CoprodLPMTerm.numGen_ldiv] at h1 ⊢; omega

/-- Multi-step rewriting preserves `numGen = 1`. -/
theorem numGen_eq_one_of_reflTransGen {u u' : CoprodLPMTerm X}
    (h : Relation.ReflTransGen CoprodLPMTerm.Step u u') (h1 : u.numGen = 1) :
    u'.numGen = 1 := by
  induction h with
  | refl => exact h1
  | tail _ hs ih => exact numGen_eq_one_of_step hs ih

/-- Coproduct syntax trees with `ℕ`-tagged occurrences of `.gen`, used to trace a surviving
generator leaf across rewrite steps. -/
inductive TagCoprodTerm (X : Type u) [One X] : Type u where
  /-- The identity constant `1`. -/
  | one : TagCoprodTerm X
  /-- A tagged occurrence of the adjoined generator. -/
  | gen : ℕ → TagCoprodTerm X
  /-- A non-identity element of `X`. -/
  | ofX : {x : X // x ≠ 1} → TagCoprodTerm X
  /-- Binary multiplication node. -/
  | mul : TagCoprodTerm X → TagCoprodTerm X → TagCoprodTerm X
  /-- Binary left-division node. -/
  | ldiv : TagCoprodTerm X → TagCoprodTerm X → TagCoprodTerm X

namespace TagCoprodTerm

/-- Erases integer tags from a `TagCoprodTerm X` to obtain a `CoprodLPMTerm X`. -/
@[expose] def erase : TagCoprodTerm X → CoprodLPMTerm X
  | .one => .one
  | .gen _ => .gen
  | .ofX a => .ofX a
  | .mul u v => .mul u.erase v.erase
  | .ldiv u v => .ldiv u.erase v.erase

/-- Erasure of `.one` is `.one`. -/
@[simp] theorem erase_one : (.one : TagCoprodTerm X).erase = .one := rfl

/-- Erasure of `.gen k` is `.gen`. -/
@[simp] theorem erase_gen (k : ℕ) : (.gen k : TagCoprodTerm X).erase = .gen := rfl

/-- Erasure of `.ofX a` is `.ofX a`. -/
@[simp] theorem erase_ofX (a : {x : X // x ≠ 1}) : (.ofX a : TagCoprodTerm X).erase = .ofX a := rfl

/-- Erasure distributes over `.mul`. -/
@[simp] theorem erase_mul (u v : TagCoprodTerm X) :
    (.mul u v : TagCoprodTerm X).erase = .mul u.erase v.erase := rfl

/-- Erasure distributes over `.ldiv`. -/
@[simp] theorem erase_ldiv (u v : TagCoprodTerm X) :
    (.ldiv u v : TagCoprodTerm X).erase = .ldiv u.erase v.erase := rfl

/-- List of all generator tags appearing in a `TagCoprodTerm X`, in left-to-right order. -/
@[expose] def tags : TagCoprodTerm X → List ℕ
  | .one | .ofX _ => []
  | .gen k => [k]
  | .mul u v | .ldiv u v => u.tags ++ v.tags

/-- Tag list of `.one` is empty. -/
@[simp] theorem tags_one : (.one : TagCoprodTerm X).tags = [] := rfl

/-- Tag list of `.gen k` is `[k]`. -/
@[simp] theorem tags_gen (k : ℕ) : (.gen k : TagCoprodTerm X).tags = [k] := rfl

/-- Tag list of `.ofX a` is empty. -/
@[simp] theorem tags_ofX (a : {x : X // x ≠ 1}) : (.ofX a : TagCoprodTerm X).tags = [] := rfl

/-- Tag list of `.mul u v` is `u.tags ++ v.tags`. -/
@[simp] theorem tags_mul (u v : TagCoprodTerm X) :
    (.mul u v : TagCoprodTerm X).tags = u.tags ++ v.tags := rfl

/-- Tag list of `.ldiv u v` is `u.tags ++ v.tags`. -/
@[simp] theorem tags_ldiv (u v : TagCoprodTerm X) :
    (.ldiv u v : TagCoprodTerm X).tags = u.tags ++ v.tags := rfl

/-- Keeps `.gen k₀` intact and replaces all other tagged generator occurrences `.gen k` (`k ≠ k₀`)
by `CoprodLPMTerm.embedX x`. -/
@[expose] noncomputable def substTag (k₀ : ℕ) (x : X) : TagCoprodTerm X → CoprodLPMTerm X
  | .one => .one
  | .gen k => if k = k₀ then .gen else CoprodLPMTerm.embedX x
  | .ofX a => .ofX a
  | .mul u v => .mul (u.substTag k₀ x) (v.substTag k₀ x)
  | .ldiv u v => .ldiv (u.substTag k₀ x) (v.substTag k₀ x)

/-- Selective replacement on `.one` yields `.one`. -/
@[simp] theorem substTag_one (k₀ : ℕ) (x : X) :
    (.one : TagCoprodTerm X).substTag k₀ x = .one := rfl

/-- Selective replacement on `.gen k` yields `if k = k₀ then .gen else embedX x`. -/
@[simp] theorem substTag_gen (k₀ : ℕ) (x : X) (k : ℕ) :
    (.gen k : TagCoprodTerm X).substTag k₀ x =
      if k = k₀ then .gen else CoprodLPMTerm.embedX x := rfl

/-- Selective replacement on `.ofX a` yields `.ofX a`. -/
@[simp] theorem substTag_ofX (k₀ : ℕ) (x : X) (a : {x : X // x ≠ 1}) :
    (.ofX a : TagCoprodTerm X).substTag k₀ x = .ofX a := rfl

/-- Selective replacement distributes over `.mul`. -/
@[simp] theorem substTag_mul (k₀ : ℕ) (x : X) (u v : TagCoprodTerm X) :
    (.mul u v : TagCoprodTerm X).substTag k₀ x =
      .mul (u.substTag k₀ x) (v.substTag k₀ x) := rfl

/-- Selective replacement distributes over `.ldiv`. -/
@[simp] theorem substTag_ldiv (k₀ : ℕ) (x : X) (u v : TagCoprodTerm X) :
    (.ldiv u v : TagCoprodTerm X).substTag k₀ x =
      .ldiv (u.substTag k₀ x) (v.substTag k₀ x) := rfl

/-- Embeds a `CoprodLPMTerm X` as a `TagCoprodTerm X` assigning dummy tag `0` to `.gen`. -/
def ofNoGen : CoprodLPMTerm X → TagCoprodTerm X
  | .one => .one
  | .gen => .gen 0
  | .ofX a => .ofX a
  | .mul u v => .mul (ofNoGen u) (ofNoGen v)
  | .ldiv u v => .ldiv (ofNoGen u) (ofNoGen v)

end TagCoprodTerm

/-- When `k₀ ∉ T.tags`, `T.substTag k₀ x` equals `substGen (embedX x) T.erase`. -/
theorem substTag_eq_substGen_of_not_mem {k₀ : ℕ} {x : X} {T : TagCoprodTerm X}
    (hk : k₀ ∉ T.tags) : T.substTag k₀ x = substGen (CoprodLPMTerm.embedX x) T.erase := by
  induction T with
  | one | ofX _ => rfl
  | gen k =>
    simp only [TagCoprodTerm.substTag_gen, TagCoprodTerm.erase_gen, substGen_gen]
    split_ifs with heq
    · exact absurd (heq ▸ List.mem_singleton_self k₀) hk
    · rfl
  | mul _ _ ihu ihv =>
    simp only [TagCoprodTerm.tags_mul, List.mem_append, not_or] at hk
    simp only [TagCoprodTerm.substTag_mul, TagCoprodTerm.erase_mul, substGen_mul, ihu hk.1,
      ihv hk.2]
  | ldiv _ _ ihu ihv =>
    simp only [TagCoprodTerm.tags_ldiv, List.mem_append, not_or] at hk
    simp only [TagCoprodTerm.substTag_ldiv, TagCoprodTerm.erase_ldiv, substGen_ldiv, ihu hk.1,
      ihv hk.2]

/-- Two tagged terms with equal erasures avoiding `k₀` have equal `substTag k₀ x`. -/
theorem substTag_eq_of_not_mem {k₀ : ℕ} {x : X} {T₁ T₂ : TagCoprodTerm X}
    (heq : T₁.erase = T₂.erase) (hk₁ : k₀ ∉ T₁.tags) (hk₂ : k₀ ∉ T₂.tags) :
    T₁.substTag k₀ x = T₂.substTag k₀ x := by
  rw [substTag_eq_substGen_of_not_mem hk₁, substTag_eq_substGen_of_not_mem hk₂, heq]

/-- Replacing non-`k₀` tags by `embedX x` preserves `CoprodLPMTerm.eval x (LPMHom.id X)`. -/
theorem eval_substTag (k₀ : ℕ) (x : X) (T : TagCoprodTerm X) :
    CoprodLPMTerm.eval x (LPMHom.id X) (T.substTag k₀ x) =
      CoprodLPMTerm.eval x (LPMHom.id X) T.erase := by
  induction T with
  | one | ofX _ => rfl
  | gen k =>
    simp only [TagCoprodTerm.substTag_gen, TagCoprodTerm.erase_gen, CoprodLPMTerm.eval_gen]
    split_ifs <;> simp only [CoprodLPMTerm.eval_gen, CoprodLPMTerm.eval_embedX, LPMHom.id_apply]
  | mul _ _ ihu ihv =>
    simp only [TagCoprodTerm.substTag_mul, TagCoprodTerm.erase_mul, CoprodLPMTerm.eval_mul, ihu,
      ihv]
  | ldiv _ _ ihu ihv =>
    simp only [TagCoprodTerm.substTag_ldiv, TagCoprodTerm.erase_ldiv, CoprodLPMTerm.eval_ldiv, ihu,
      ihv]

/-- If `k₀ ∉ T.tags`, then `T.substTag k₀ x` contains no `.gen` occurrences. -/
theorem numGen_substTag_of_not_mem {k₀ : ℕ} {x : X} {T : TagCoprodTerm X}
    (hk : k₀ ∉ T.tags) : (T.substTag k₀ x).numGen = 0 := by
  induction T with
  | one | ofX _ => rfl
  | gen k =>
    simp only [TagCoprodTerm.substTag_gen]
    split_ifs with heq
    · exact absurd (heq ▸ List.mem_singleton_self k₀) hk
    · exact CoprodLPMTerm.numGen_embedX x
  | mul _ _ ihu ihv =>
    simp only [TagCoprodTerm.tags_mul, List.mem_append, not_or] at hk
    simp only [TagCoprodTerm.substTag_mul, CoprodLPMTerm.numGen_mul, ihu hk.1, ihv hk.2]
  | ldiv _ _ ihu ihv =>
    simp only [TagCoprodTerm.tags_ldiv, List.mem_append, not_or] at hk
    simp only [TagCoprodTerm.substTag_ldiv, CoprodLPMTerm.numGen_ldiv, ihu hk.1, ihv hk.2]

/-- If `T.tags` is duplicate-free and `k₀ ∈ T.tags`, then `T.substTag k₀ x` contains exactly one
`.gen` occurrence. -/
theorem numGen_substTag_of_mem {k₀ : ℕ} {x : X} {T : TagCoprodTerm X}
    (hnd : T.tags.Nodup) (hk : k₀ ∈ T.tags) : (T.substTag k₀ x).numGen = 1 := by
  induction T with
  | one | ofX _ => cases hk
  | gen k =>
    simp only [TagCoprodTerm.tags_gen, List.mem_singleton] at hk; subst hk
    simp only [TagCoprodTerm.substTag_gen, ↓reduceIte, CoprodLPMTerm.numGen_gen]
  | mul u v ihu ihv =>
    have hsp := List.nodup_append.mp hnd
    rcases List.mem_append.mp hk with hk₁ | hk₂
    · simp only [TagCoprodTerm.substTag_mul, CoprodLPMTerm.numGen_mul, ihu hsp.1 hk₁,
        numGen_substTag_of_not_mem (fun h ↦ hsp.2.2 k₀ hk₁ k₀ h rfl)]
    · simp only [TagCoprodTerm.substTag_mul, CoprodLPMTerm.numGen_mul,
        numGen_substTag_of_not_mem (fun h ↦ hsp.2.2 k₀ h k₀ hk₂ rfl), ihv hsp.2.1 hk₂]
  | ldiv u v ihu ihv =>
    have hsp := List.nodup_append.mp hnd
    rcases List.mem_append.mp hk with hk₁ | hk₂
    · simp only [TagCoprodTerm.substTag_ldiv, CoprodLPMTerm.numGen_ldiv, ihu hsp.1 hk₁,
        numGen_substTag_of_not_mem (fun h ↦ hsp.2.2 k₀ hk₁ k₀ h rfl)]
    · simp only [TagCoprodTerm.substTag_ldiv, CoprodLPMTerm.numGen_ldiv,
        numGen_substTag_of_not_mem (fun h ↦ hsp.2.2 k₀ h k₀ hk₂ rfl), ihv hsp.2.1 hk₂]

private lemma erase_ofNoGen_embedX (y : X) :
    (TagCoprodTerm.ofNoGen (CoprodLPMTerm.embedX y)).erase = CoprodLPMTerm.embedX y := by
  by_cases hy : y = 1
  · subst hy
    simp only [CoprodLPMTerm.embedX_one, TagCoprodTerm.ofNoGen, TagCoprodTerm.erase_one]
  · simp only [CoprodLPMTerm.embedX_of_ne hy, TagCoprodTerm.ofNoGen, TagCoprodTerm.erase_ofX]

private lemma tags_ofNoGen_embedX (y : X) :
    (TagCoprodTerm.ofNoGen (CoprodLPMTerm.embedX y)).tags = [] := by
  by_cases hy : y = 1
  · subst hy
    simp only [CoprodLPMTerm.embedX_one, TagCoprodTerm.ofNoGen, TagCoprodTerm.tags_one]
  · simp only [CoprodLPMTerm.embedX_of_ne hy, TagCoprodTerm.ofNoGen, TagCoprodTerm.tags_ofX]

private def tagFrom (n : ℕ) : CoprodLPMTerm X → TagCoprodTerm X × ℕ
  | .one => (.one, n)
  | .gen => (.gen n, n + 1)
  | .ofX a => (.ofX a, n)
  | .mul u v => let p₁ := tagFrom n u; let p₂ := tagFrom p₁.2 v; (.mul p₁.1 p₂.1, p₂.2)
  | .ldiv u v => let p₁ := tagFrom n u; let p₂ := tagFrom p₁.2 v; (.ldiv p₁.1 p₂.1, p₂.2)

private lemma tagFrom_pair_bound {n m₁ m₂ : ℕ} {t₁ t₂ : List ℕ}
    (hle₁ : n ≤ m₁) (hle₂ : m₁ ≤ m₂)
    (hbd₁ : ∀ k ∈ t₁, n ≤ k ∧ k < m₁) (hbd₂ : ∀ k ∈ t₂, m₁ ≤ k ∧ k < m₂)
    (hnd₁ : t₁.Nodup) (hnd₂ : t₂.Nodup) :
    (∀ k ∈ t₁ ++ t₂, n ≤ k ∧ k < m₂) ∧ (t₁ ++ t₂).Nodup := by
  refine ⟨fun k hk ↦ ?_, List.nodup_append.mpr ⟨hnd₁, hnd₂, fun a ha b hb heq ↦
    absurd ((hbd₁ a ha).2.trans_le (heq ▸ (hbd₂ b hb).1)) (lt_irrefl a)⟩⟩
  rcases List.mem_append.mp hk with hk₁ | hk₂
  · exact ⟨(hbd₁ k hk₁).1, (hbd₁ k hk₁).2.trans_le hle₂⟩
  · exact ⟨hle₁.trans (hbd₂ k hk₂).1, (hbd₂ k hk₂).2⟩

private lemma tagFrom_spec (n : ℕ) (t : CoprodLPMTerm X) :
    n ≤ (tagFrom n t).2 ∧ (tagFrom n t).1.erase = t ∧
      (∀ k ∈ (tagFrom n t).1.tags, n ≤ k ∧ k < (tagFrom n t).2) ∧
      (tagFrom n t).1.tags.Nodup := by
  induction t generalizing n with
  | one | ofX _ =>
    dsimp only [tagFrom, TagCoprodTerm.erase, TagCoprodTerm.tags]
    exact ⟨le_rfl, rfl, fun _ h ↦ False.elim (List.not_mem_nil h), List.nodup_nil⟩
  | gen =>
    dsimp only [tagFrom, TagCoprodTerm.erase, TagCoprodTerm.tags]
    refine ⟨Nat.le_succ n, rfl, fun k hk ↦ ?_, by simp⟩
    simp only [List.mem_singleton] at hk; omega
  | mul u v ihu ihv | ldiv u v ihu ihv =>
    rcases ihu n with ⟨hle₁, her₁, hbd₁, hnd₁⟩
    rcases ihv (tagFrom n u).2 with ⟨hle₂, her₂, hbd₂, hnd₂⟩
    have hp := tagFrom_pair_bound hle₁ hle₂ hbd₁ hbd₂ hnd₁ hnd₂
    exact ⟨hle₁.trans hle₂, by simp only [tagFrom, TagCoprodTerm.erase, her₁, her₂], hp.1, hp.2⟩

private lemma substTag_step_of_not_mem {k₀ : ℕ} {x : X} {A B : TagCoprodTerm X}
    (hA : k₀ ∉ A.tags) (hB : k₀ ∉ B.tags) (hs : CoprodLPMTerm.Step A.erase B.erase) :
    CoprodLPMTerm.Step (A.substTag k₀ x) (B.substTag k₀ x) := by
  rw [substTag_eq_substGen_of_not_mem hA, substTag_eq_substGen_of_not_mem hB]
  exact step_substGen _ hs

private lemma tag_step_lift_left {x : X}
    (op : CoprodLPMTerm X → CoprodLPMTerm X → CoprodLPMTerm X)
    (top : TagCoprodTerm X → TagCoprodTerm X → TagCoprodTerm X)
    (her : ∀ u v, (top u v).erase = op u.erase v.erase)
    (htags : ∀ u v, (top u v).tags = u.tags ++ v.tags)
    (hsubst : ∀ k₀ u v, (top u v).substTag k₀ x = op (u.substTag k₀ x) (v.substTag k₀ x))
    (hop : ∀ {u u'} v, CoprodLPMTerm.Step u u' → CoprodLPMTerm.Step (op u v) (op u' v))
    {u u' v : CoprodLPMTerm X} (huu' : CoprodLPMTerm.Step u u')
    {A₁ A₂ : TagCoprodTerm X} (h1 : A₁.erase = u) (h2 : A₂.erase = v)
    (hnd : (A₁.tags ++ A₂.tags).Nodup)
    (ih : A₁.erase = u → A₁.tags.Nodup →
      ∃ B₁ : TagCoprodTerm X, B₁.erase = u' ∧ B₁.tags.Nodup ∧ B₁.tags ⊆ A₁.tags ∧
        ∀ k₀ ∈ B₁.tags, CoprodLPMTerm.Step (A₁.substTag k₀ x) (B₁.substTag k₀ x)) :
    ∃ B : TagCoprodTerm X, B.erase = op u' v ∧ B.tags.Nodup ∧ B.tags ⊆ A₁.tags ++ A₂.tags ∧
      ∀ k₀ ∈ B.tags, CoprodLPMTerm.Step ((top A₁ A₂).substTag k₀ x) (B.substTag k₀ x) := by
  have hsp := List.nodup_append.mp hnd
  rcases ih h1 hsp.1 with ⟨B₁, hB₁_er, hB₁_nd, hB₁_sub, hB₁_st⟩
  refine ⟨top B₁ A₂, by rw [her, hB₁_er, h2],
    by rw [htags]; exact List.nodup_append.mpr ⟨hB₁_nd, hsp.2.1, fun k hx k' hy ↦
      hsp.2.2 k (hB₁_sub hx) k' hy⟩,
    by rw [htags]; exact List.append_subset.mpr ⟨fun _ h ↦ List.mem_append_left _ (hB₁_sub h),
      fun _ h ↦ List.mem_append_right _ h⟩, fun k₀ hk₀ ↦ ?_⟩
  rw [htags] at hk₀; rw [hsubst, hsubst]
  rcases List.mem_append.mp hk₀ with hk₁ | hk₂
  · exact hop _ (hB₁_st k₀ hk₁)
  · have hnot₁ : k₀ ∉ A₁.tags := fun h ↦ hsp.2.2 k₀ h k₀ hk₂ rfl
    exact hop _ (substTag_step_of_not_mem hnot₁ (fun h ↦ hnot₁ (hB₁_sub h))
      (by rw [h1, hB₁_er]; exact huu'))

private lemma tag_step_lift_right {x : X}
    (op : CoprodLPMTerm X → CoprodLPMTerm X → CoprodLPMTerm X)
    (top : TagCoprodTerm X → TagCoprodTerm X → TagCoprodTerm X)
    (her : ∀ u v, (top u v).erase = op u.erase v.erase)
    (htags : ∀ u v, (top u v).tags = u.tags ++ v.tags)
    (hsubst : ∀ k₀ u v, (top u v).substTag k₀ x = op (u.substTag k₀ x) (v.substTag k₀ x))
    (hop : ∀ u {v v'}, CoprodLPMTerm.Step v v' → CoprodLPMTerm.Step (op u v) (op u v'))
    {u v v' : CoprodLPMTerm X} (hvv' : CoprodLPMTerm.Step v v')
    {A₁ A₂ : TagCoprodTerm X} (h1 : A₁.erase = u) (h2 : A₂.erase = v)
    (hnd : (A₁.tags ++ A₂.tags).Nodup)
    (ih : A₂.erase = v → A₂.tags.Nodup →
      ∃ B₂ : TagCoprodTerm X, B₂.erase = v' ∧ B₂.tags.Nodup ∧ B₂.tags ⊆ A₂.tags ∧
        ∀ k₀ ∈ B₂.tags, CoprodLPMTerm.Step (A₂.substTag k₀ x) (B₂.substTag k₀ x)) :
    ∃ B : TagCoprodTerm X, B.erase = op u v' ∧ B.tags.Nodup ∧ B.tags ⊆ A₁.tags ++ A₂.tags ∧
      ∀ k₀ ∈ B.tags, CoprodLPMTerm.Step ((top A₁ A₂).substTag k₀ x) (B.substTag k₀ x) := by
  have hsp := List.nodup_append.mp hnd
  rcases ih h2 hsp.2.1 with ⟨B₂, hB₂_er, hB₂_nd, hB₂_sub, hB₂_st⟩
  refine ⟨top A₁ B₂, by rw [her, h1, hB₂_er],
    by rw [htags]; exact List.nodup_append.mpr ⟨hsp.1, hB₂_nd, fun k hx k' hy ↦
      hsp.2.2 k hx k' (hB₂_sub hy)⟩,
    by rw [htags]; exact List.append_subset.mpr ⟨fun _ h ↦ List.mem_append_left _ h,
      fun _ h ↦ List.mem_append_right _ (hB₂_sub h)⟩, fun k₀ hk₀ ↦ ?_⟩
  rw [htags] at hk₀; rw [hsubst, hsubst]
  rcases List.mem_append.mp hk₀ with hk₁ | hk₂
  · have hnot₂ : k₀ ∉ A₂.tags := fun h ↦ hsp.2.2 k₀ hk₁ k₀ h rfl
    exact hop _ (substTag_step_of_not_mem hnot₂ (fun h ↦ hnot₂ (hB₂_sub h))
      (by rw [h2, hB₂_er]; exact hvv'))
  · exact hop _ (hB₂_st k₀ hk₂)

private lemma tag_step_lift_embedX (x y : X) (A : TagCoprodTerm X) :
    ∃ B : TagCoprodTerm X, B.erase = CoprodLPMTerm.embedX y ∧ B.tags.Nodup ∧ B.tags ⊆ A.tags ∧
      ∀ k₀ ∈ B.tags, CoprodLPMTerm.Step (A.substTag k₀ x) (B.substTag k₀ x) := by
  refine ⟨.ofNoGen (CoprodLPMTerm.embedX y), erase_ofNoGen_embedX y, ?_⟩
  rw [tags_ofNoGen_embedX]; exact ⟨List.nodup_nil, List.nil_subset _, fun _ h ↦ nomatch h⟩

private lemma tag_step_lift {x : X} :
    ∀ {e u : CoprodLPMTerm X} {A : TagCoprodTerm X},
      A.erase = e → A.tags.Nodup → CoprodLPMTerm.Step e u →
      ∃ B : TagCoprodTerm X, B.erase = u ∧ B.tags.Nodup ∧ B.tags ⊆ A.tags ∧
        ∀ k₀ ∈ B.tags, CoprodLPMTerm.Step (A.substTag k₀ x) (B.substTag k₀ x) := by
  intro e u A heq hnd hs
  induction hs generalizing A with
  | mul_ldiv =>
    cases A with
    | mul A₁ A₂ => cases A₂ with
      | ldiv A₂₁ A₂₂ =>
        rcases CoprodLPMTerm.mul.inj heq with ⟨hv₁, hdiv⟩
        rcases CoprodLPMTerm.ldiv.inj hdiv with ⟨hv₂, hw⟩
        have hsp₁ := List.nodup_append.mp hnd; have hsp₂ := List.nodup_append.mp hsp₁.2.1
        refine ⟨A₂₂, hw, hsp₂.2.1,
          fun _ hk ↦ List.mem_append_right _ (List.mem_append_right _ hk), fun k₀ hk₀ ↦ ?_⟩
        have hk₁ : k₀ ∉ A₁.tags := fun h ↦ hsp₁.2.2 k₀ h k₀ (List.mem_append_right _ hk₀) rfl
        have hk₂ : k₀ ∉ A₂₁.tags := fun h ↦ hsp₂.2.2 k₀ h k₀ hk₀ rfl
        rw [TagCoprodTerm.substTag, TagCoprodTerm.substTag,
          substTag_eq_of_not_mem (x := x) (hv₁.trans hv₂.symm) hk₁ hk₂]
        exact .mul_ldiv _ _
      | _ => simp [TagCoprodTerm.erase] at heq
    | _ => simp [TagCoprodTerm.erase] at heq
  | one_mul =>
    cases A with
    | mul A₁ A₂ => cases A₁ with
      | one => exact ⟨A₂, (CoprodLPMTerm.mul.inj heq).2, hnd, fun _ h ↦ h, fun _ _ ↦ .one_mul _⟩
      | _ => simp [TagCoprodTerm.erase] at heq
    | _ => simp [TagCoprodTerm.erase] at heq
  | mul_one =>
    cases A with
    | mul A₁ A₂ => cases A₂ with
      | one =>
        simp only [TagCoprodTerm.tags, List.append_nil] at hnd ⊢
        exact ⟨A₁, (CoprodLPMTerm.mul.inj heq).1, hnd, fun _ h ↦ h, fun _ _ ↦ .mul_one _⟩
      | _ => simp [TagCoprodTerm.erase] at heq
    | _ => simp [TagCoprodTerm.erase] at heq
  | one_ldiv =>
    cases A with
    | ldiv A₁ A₂ => cases A₁ with
      | one => exact ⟨A₂, (CoprodLPMTerm.ldiv.inj heq).2, hnd, fun _ h ↦ h, fun _ _ ↦ .one_ldiv _⟩
      | _ => simp [TagCoprodTerm.erase] at heq
    | _ => simp [TagCoprodTerm.erase] at heq
  | ofX_mul a b => exact tag_step_lift_embedX x (a.1 * b.1) A
  | ofX_ldiv a b => exact tag_step_lift_embedX x (LeftPseudocancellativeMagma.ldiv a.1 b.1) A
  | ofX_ldiv_one a => exact tag_step_lift_embedX x (LeftPseudocancellativeMagma.ldiv a.1 1) A
  | mul_left _ huu' ih =>
    cases A with
    | mul A₁ A₂ =>
      exact tag_step_lift_left .mul .mul (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
        CoprodLPMTerm.Step.mul_left huu' (CoprodLPMTerm.mul.inj heq).1
        (CoprodLPMTerm.mul.inj heq).2 hnd ih
    | _ => simp [TagCoprodTerm.erase] at heq
  | mul_right _ hvv' ih =>
    cases A with
    | mul A₁ A₂ =>
      exact tag_step_lift_right .mul .mul (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
        CoprodLPMTerm.Step.mul_right hvv' (CoprodLPMTerm.mul.inj heq).1
        (CoprodLPMTerm.mul.inj heq).2 hnd ih
    | _ => simp [TagCoprodTerm.erase] at heq
  | ldiv_left _ huu' ih =>
    cases A with
    | ldiv A₁ A₂ =>
      exact tag_step_lift_left .ldiv .ldiv (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
        CoprodLPMTerm.Step.ldiv_left huu' (CoprodLPMTerm.ldiv.inj heq).1
        (CoprodLPMTerm.ldiv.inj heq).2 hnd ih
    | _ => simp [TagCoprodTerm.erase] at heq
  | ldiv_right _ hvv' ih =>
    cases A with
    | ldiv A₁ A₂ =>
      exact tag_step_lift_right .ldiv .ldiv (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
        CoprodLPMTerm.Step.ldiv_right hvv' (CoprodLPMTerm.ldiv.inj heq).1
        (CoprodLPMTerm.ldiv.inj heq).2 hnd ih
    | _ => simp [TagCoprodTerm.erase] at heq

private lemma tag_reflTransGen_lift {x : X} {A : TagCoprodTerm X} {u : CoprodLPMTerm X}
    (hnd : A.tags.Nodup) (hs : Relation.ReflTransGen CoprodLPMTerm.Step A.erase u) :
    ∃ B : TagCoprodTerm X, B.erase = u ∧ B.tags.Nodup ∧ B.tags ⊆ A.tags ∧
      ∀ k₀ ∈ B.tags,
        Relation.ReflTransGen CoprodLPMTerm.Step (A.substTag k₀ x) (B.substTag k₀ x) := by
  induction hs with
  | refl => exact ⟨A, rfl, hnd, fun _ h ↦ h, fun _ _ ↦ .refl⟩
  | tail _ hbc ih =>
    rcases ih with ⟨B₁, hB₁_er, hB₁_nd, hB₁_sub, hB₁_st⟩
    rcases tag_step_lift hB₁_er hB₁_nd hbc with ⟨B₂, hB₂_er, hB₂_nd, hB₂_sub, hB₂_st⟩
    exact ⟨B₂, hB₂_er, hB₂_nd, fun _ h ↦ hB₁_sub (hB₂_sub h),
      fun k₀ hk₀ ↦ (hB₁_st k₀ (hB₂_sub hk₀)).tail (hB₂_st k₀ hk₀)⟩

/-- Given a reduction sequence `W →* .gen` in `CoprodLPMTerm X`, equips `W` with pairwise
distinct tags `T₀` and finds a surviving tag `k₀` such that replacing all tags `k ≠ k₀` in `T₀`
by `CoprodLPMTerm.embedX x` still reduces to `.gen`. -/
theorem exists_tag_reflTransGen_gen (x : X) (W : CoprodLPMTerm X)
    (hs : Relation.ReflTransGen CoprodLPMTerm.Step W .gen) :
    ∃ T₀ : TagCoprodTerm X, T₀.erase = W ∧ T₀.tags.Nodup ∧
      ∃ k₀ ∈ T₀.tags,
        Relation.ReflTransGen CoprodLPMTerm.Step (T₀.substTag k₀ x) .gen := by
  rcases tagFrom_spec (X := X) 0 W with ⟨_, her, _, hnd⟩
  set T₀ := (tagFrom (X := X) 0 W).1
  have hs' : Relation.ReflTransGen CoprodLPMTerm.Step T₀.erase .gen := her ▸ hs
  rcases tag_reflTransGen_lift hnd hs' with ⟨B, hB_er, _, hB_sub, hB_st⟩
  cases B with
  | gen k₀ =>
    have hk₀_B : k₀ ∈ (TagCoprodTerm.gen k₀ : TagCoprodTerm X).tags := List.mem_singleton_self k₀
    refine ⟨T₀, her, hnd, k₀, hB_sub hk₀_B, ?_⟩
    simpa only [TagCoprodTerm.substTag_gen, ↓reduceIte] using hB_st k₀ hk₀_B
  | _ => simp [TagCoprodTerm.erase] at hB_er

end TaggedRewriting

end Papers.arxiv_2409_19076
