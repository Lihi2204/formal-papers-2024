module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Themba Dube, Amartya Goswami, "On z-elements of multiplicative lattices", arXiv:2405.11670v1,
https://arxiv.org/abs/2405.11670. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2405_11670.ZElements

/-!
# Section 4: $z$-Closure Operators and Nuclei

This module formalizes Section 4 (including Subsection 4.1 on nuclei) of Themba Dube and
Amartya Goswami, *On $z$-elements of multiplicative lattices* (`arXiv:2405.11670v1`):

- Definition of the $z$-closure operator $\mathrm{c}\ell(a) = \bigwedge \{z \in \mathcal{Z}(L)
  \mid a \le z\}$ (`zClosure`) and its remark formulation $\mathcal{I}\mathcal{V}(a)$.
- Proposition 4.4: all 13 properties of $\mathrm{c}\ell$ (smallest $z$-element
  above $a$, fixed-point characterization, $\mathrm{c}\ell(a) = \top \iff a = \top$,
  $\mathrm{c}\ell(\bot) = \bot$ in semisimple lattices, monotonicity, idempotence,
  $\sqrt{a} \le \mathrm{c}\ell(a)$, $\sqrt{\mathrm{c}\ell(a)} = \mathrm{c}\ell(\sqrt{a})$,
  $\mathrm{c}\ell(a b) = \mathrm{c}\ell(a) \mathrm{c}\ell(b)$ in $szi$-multiplicative lattices,
  $\mathrm{c}\ell(a b) = \mathrm{c}\ell(a \wedge b) = \mathrm{c}\ell(a) \wedge \mathrm{c}\ell(b)$,
  $\mathrm{c}\ell(a) \vee \mathrm{c}\ell(b) \le \mathrm{c}\ell(a \vee b) =
  \mathrm{c}\ell(\mathrm{c}\ell(a) \vee \mathrm{c}\ell(b))$,
  $\mathrm{c}\ell(a) \le \mathsf{m}_a$ with equality for $a \in \mathcal{Z}(L)$ — in fact
  unconditionally $\mathrm{c}\ell(a) = \mathsf{m}_a$, and $\mathrm{c}\ell(a^n) = \mathrm{c}\ell(a)$
  for $n \ge 1$).
- Proposition 4.6: equivalent criteria for closure of $\mathcal{Z}(L)$ under
  joins (repaired for arbitrary joins; see `README.md#formalization-notes`).
- Proposition 4.7: four equivalent characterizations of $pz$-multiplicative
  lattices.
- Subsection 4.1:
  - Proposition 4.8: quantic nucleus multiplication identities for $\mathrm{c}\ell$ in an
    $szi$-multiplicative lattice (and unconditionally for `zClosure`).
  - Theorem 4.9: $\mathcal{Z}(L)$ as a multiplicative lattice with
    $a \odot b = \mathrm{c}\ell(a b)$, surjectivity of $\mathrm{c}\ell : L \to \mathcal{Z}(L)$,
    and Niefield–Rosenthal factorization of every surjective multiplicative lattice homomorphism.
  - Theorem 4.10: $\mathcal{Z}(L)$ is a compact frame (i.e. a frame whose top element is compact).

## Main declarations

- `Papers.arxiv_2405_11670.zClosure`, `Papers.arxiv_2405_11670.zClosure_eq_basicZ`.
- `Papers.arxiv_2405_11670.isZElement_zClosure`, `Papers.arxiv_2405_11670.le_zClosure`,
  `Papers.arxiv_2405_11670.zClosure_le_of_isZElement`,
  `Papers.arxiv_2405_11670.zClosure_eq_self_iff`,
  `Papers.arxiv_2405_11670.zClosure_eq_top_iff`,
  `Papers.arxiv_2405_11670.zClosure_bot_of_isSemisimple`,
  `Papers.arxiv_2405_11670.zClosure_mono`, `Papers.arxiv_2405_11670.zClosure_zClosure`,
  `Papers.arxiv_2405_11670.radical_le_zClosure`, `Papers.arxiv_2405_11670.radical_zClosure_eq`,
  `Papers.arxiv_2405_11670.zClosure_mul_eq_mul_of_isSZI`,
  `Papers.arxiv_2405_11670.zClosure_mul_eq_inf`, `Papers.arxiv_2405_11670.zClosure_inf_eq_inf`,
  `Papers.arxiv_2405_11670.zClosure_sup_zClosure`, `Papers.arxiv_2405_11670.zClosure_le_basicZ`,
  `Papers.arxiv_2405_11670.zClosure_pow`.
- `Papers.arxiv_2405_11670.isZElement_sup_iff_zClosure_sup`,
  `Papers.arxiv_2405_11670.isZElement_sSup_iff_zClosure_sSup`,
  `Papers.arxiv_2405_11670.isCompactZElement_sSup_of_sup_closed`.
- `Papers.arxiv_2405_11670.isPZ_tfae`.
- `Papers.arxiv_2405_11670.zClosureQuanticNucleus`,
  `Papers.arxiv_2405_11670.zClosure_mul_identities`,
  `Papers.arxiv_2405_11670.ZElements`, `Papers.arxiv_2405_11670.ZElements.instFrame`,
  `Papers.arxiv_2405_11670.ZElements.isCompactElement_top`.

## Source correspondence

All references are to `main.tex` (`arXiv:2405.11670v1`):
- Equation (4.1) & Remark 4.2: `zClosure`, `zClosure_def`, `zClosure_eq_basicZ`.
- Proposition 4.4:
  - (1) `isZElement_zClosure`, `le_zClosure`, `zClosure_le_of_isZElement`
  - (2) `zClosure_eq_self_iff`
  - (3) `zClosure_eq_top_iff`
  - (4) `zClosure_bot_of_isSemisimple`
  - (5) `zClosure_mono`
  - (6) `zClosure_zClosure`
  - (7) `radical_le_zClosure`
  - (8) `radical_zClosure_eq`
  - (9) `zClosure_mul_eq_mul_of_isSZI`
  - (10) `zClosure_mul_eq_inf`, `zClosure_inf_eq_inf`
  - (11) `sup_zClosure_le_zClosure_sup`, `zClosure_sup_zClosure`
  - (12) `zClosure_le_basicZ`, `zClosure_eq_basicZ_of_isZElement`
  - (13) `zClosure_pow`
- Proposition 4.6: `isZElement_sup_iff_zClosure_sup`,
  `isZElement_sSup_iff_zClosure_sSup`, `isCompactZElement_sSup_of_sup_closed`.
- Proposition 4.7: `isPZ_tfae`.
- Subsection 4.1:
  - Proposition 4.8: `zClosure_mul_identities`.
  - Theorem 4.9: `zClosureQuanticNucleus`, `ZElements`, `ZElements.mul_val`,
    `zClosureHom`, `zClosureHom_surjective`, `QuanticNucleus.fixedIsoOfSurjective`.
  - Theorem 4.10: `ZElements.instFrame`, `ZElements.isCompactElement_top`.

## Formalization Notes

See `README.md#formalization-notes` for Proposition 4.6 ((1) ⇒ (3) fails for
$\mathcal{Z}(L)$ and holds for compact $z$-elements; counterexample in `Errata.lean`).
-/

public section

namespace Papers.arxiv_2405_11670

open MultiplicativeLattice

section ZClosureBasic

variable {L : Type*} [CompleteLattice L]

/-- The $z$-closure operator $\mathrm{c}\ell(a) = \bigwedge \{z \in \mathcal{Z}(L) \mid a \le z\}$
on a multiplicative lattice. -/
@[expose] def zClosure (a : L) : L :=
  sInf {z : L | IsZElement z ∧ a ≤ z}

/-- Definitional unfolding of `Papers.arxiv_2405_11670.zClosure`. -/
theorem zClosure_def (a : L) : zClosure a = sInf {z : L | IsZElement z ∧ a ≤ z} := rfl

/-- **Proposition 4.4(1)**: $\mathrm{c}\ell(a)$ is a $z$-element. -/
@[simp]
theorem isZElement_zClosure (a : L) : IsZElement (zClosure a) :=
  isZElement_sInf fun _ hz ↦ hz.1

/-- **Proposition 4.4(1)**: $a \le \mathrm{c}\ell(a)$. -/
theorem le_zClosure (a : L) : a ≤ zClosure a :=
  le_sInf fun _ hz ↦ hz.2

/-- **Proposition 4.4(1)**: $\mathrm{c}\ell(a)$ is the smallest $z$-element
above $a$. -/
theorem zClosure_le_of_isZElement {a z : L} (hz : IsZElement z) (haz : a ≤ z) :
    zClosure a ≤ z :=
  sInf_le ⟨hz, haz⟩

/-- Adjunction characterization: for $z \in \mathcal{Z}(L)$, $\mathrm{c}\ell(a) \le z \iff
a \le z$. -/
theorem zClosure_le_iff {a z : L} (hz : IsZElement z) : zClosure a ≤ z ↔ a ≤ z :=
  ⟨fun h ↦ (le_zClosure a).trans h, zClosure_le_of_isZElement hz⟩

/-- Under the definition $x \in \mathcal{Z}(L) \iff \mathsf{m}_x = x$, the $z$-closure
$\mathrm{c}\ell(a)$ coincides with the basic $z$-element $\mathsf{m}_a$. -/
theorem zClosure_eq_basicZ (a : L) : zClosure a = basicZ a :=
  le_antisymm (zClosure_le_of_isZElement (isZElement_basicZ a) (le_basicZ a))
    (isZElement_iff_basicZ_le.mp (isZElement_zClosure a) (le_zClosure a))

/-- **Proposition 4.4(2)**: $\mathrm{c}\ell(a) = a$ if and only if
$a \in \mathcal{Z}(L)$. -/
theorem zClosure_eq_self_iff {a : L} : zClosure a = a ↔ IsZElement a := by
  rw [zClosure_eq_basicZ, isZElement_iff_basicZ_eq]

/-- **Proposition 4.4(4)**: if $L$ is semisimple, then
$\mathrm{c}\ell(\bot) = \bot$. -/
theorem zClosure_bot_of_isSemisimple (hss : IsSemisimple L) : zClosure (⊥ : L) = ⊥ :=
  zClosure_eq_self_iff.mpr (isZElement_bot_of_isSemisimple hss)

/-- **Proposition 4.4(5)**: $\mathrm{c}\ell$ is monotone. -/
theorem zClosure_mono : Monotone (zClosure : L → L) := fun _ _ hab ↦
  zClosure_le_of_isZElement (isZElement_zClosure _) (hab.trans (le_zClosure _))

/-- **Proposition 4.4(6)**:
$\mathrm{c}\ell(\mathrm{c}\ell(a)) = \mathrm{c}\ell(a)$. -/
@[simp, grind =]
theorem zClosure_zClosure (a : L) : zClosure (zClosure a) = zClosure a :=
  zClosure_eq_self_iff.mpr (isZElement_zClosure a)

/-- $\mathrm{c}\ell(\top) = \top$. -/
@[simp]
theorem zClosure_top : zClosure (⊤ : L) = ⊤ :=
  top_unique (le_zClosure ⊤)

/-- **Proposition 4.4(3)**: if $\top$ is compact, then
$\mathrm{c}\ell(a) = \top$ if and only if $a = \top$. -/
theorem zClosure_eq_top_iff (htop : IsCompactElement (⊤ : L)) {a : L} :
    zClosure a = ⊤ ↔ a = ⊤ := by
  constructor
  · intro h
    by_contra ha
    obtain ⟨m, hm, ham⟩ := exists_isMaximal_le htop (lt_top_iff_ne_top.mpr ha)
    have hle : zClosure a ≤ m := zClosure_le_of_isZElement (isZElement_of_isMaximal hm) ham
    rw [h] at hle
    exact hm.1.ne (top_unique hle)
  · rintro rfl
    exact zClosure_top

/-- **Proposition 4.4(11) (part 1)**:
$\mathrm{c}\ell(a) \vee \mathrm{c}\ell(b) \le \mathrm{c}\ell(a \vee b)$. -/
theorem sup_zClosure_le_zClosure_sup (a b : L) :
    zClosure a ⊔ zClosure b ≤ zClosure (a ⊔ b) :=
  sup_le (zClosure_mono le_sup_left) (zClosure_mono le_sup_right)

/-- **Proposition 4.4(11) (part 2)**:
$\mathrm{c}\ell(a \vee b) = \mathrm{c}\ell(\mathrm{c}\ell(a) \vee \mathrm{c}\ell(b))$. -/
theorem zClosure_sup_zClosure (a b : L) :
    zClosure (a ⊔ b) = zClosure (zClosure a ⊔ zClosure b) :=
  le_antisymm
    (zClosure_mono (sup_le_sup (le_zClosure a) (le_zClosure b)))
    ((zClosure_le_iff (isZElement_zClosure (a ⊔ b))).mpr (sup_zClosure_le_zClosure_sup a b))

/-- **Proposition 4.4(12)**: $\mathrm{c}\ell(a) \le \mathsf{m}_a$, and if
$a \in \mathcal{Z}(L)$ then $\mathrm{c}\ell(a) = \mathsf{m}_a$. -/
theorem zClosure_le_basicZ (a : L) : zClosure a ≤ basicZ a :=
  (zClosure_eq_basicZ a).le

/-- **Proposition 4.4(12) (equality clause)**: if $a \in \mathcal{Z}(L)$, then
$\mathrm{c}\ell(a) = \mathsf{m}_a$. -/
theorem zClosure_eq_basicZ_of_isZElement {a : L} (_ha : IsZElement a) :
    zClosure a = basicZ a :=
  zClosure_eq_basicZ a

/-- **Proposition 4.6 ((1) ↔ (2))**: $\mathcal{Z}(L)$ is closed under binary joins
if and only if $\mathrm{c}\ell(a \vee b) = \mathrm{c}\ell(a) \vee \mathrm{c}\ell(b)$ for all
$a, b \in L$. -/
theorem isZElement_sup_iff_zClosure_sup :
    (∀ ⦃a b : L⦄, IsZElement a → IsZElement b → IsZElement (a ⊔ b)) ↔
      (∀ a b : L, zClosure (a ⊔ b) = zClosure a ⊔ zClosure b) := by
  constructor
  · intro hsup a b
    apply le_antisymm _ (sup_zClosure_le_zClosure_sup a b)
    exact zClosure_le_of_isZElement
      (hsup (isZElement_zClosure a) (isZElement_zClosure b))
      (sup_le_sup (le_zClosure a) (le_zClosure b))
  · intro hcl a b ha hb
    rw [← zClosure_eq_self_iff, hcl, zClosure_eq_self_iff.mpr ha, zClosure_eq_self_iff.mpr hb]

/-- **Proposition 4.6 ((3) ↔ (4))**: $\mathcal{Z}(L)$ is closed under arbitrary
joins if and only if $\mathrm{c}\ell(\bigvee_i a_i) = \bigvee_i \mathrm{c}\ell(a_i)$ for every
indexed family $\{a_i\}$. -/
theorem isZElement_sSup_iff_zClosure_sSup :
    (∀ S : Set L, (∀ a ∈ S, IsZElement a) → IsZElement (sSup S)) ↔
      (∀ S : Set L, zClosure (sSup S) = sSup (zClosure '' S)) := by
  constructor
  · intro hsSup S
    apply le_antisymm
    · refine zClosure_le_of_isZElement (hsSup _ ?_) (sSup_le fun a ha ↦
        (le_zClosure a).trans (le_sSup (Set.mem_image_of_mem zClosure ha)))
      rintro _ ⟨a, _, rfl⟩
      exact isZElement_zClosure a
    · refine sSup_le ?_
      rintro _ ⟨a, ha, rfl⟩
      exact zClosure_mono (le_sSup ha)
  · intro hcl S hS
    rw [← zClosure_eq_self_iff, hcl]
    apply le_antisymm
    · refine sSup_le ?_
      rintro _ ⟨a, ha, rfl⟩
      rw [zClosure_eq_self_iff.mpr (hS a ha)]
      exact le_sSup ha
    · exact sSup_le fun a ha ↦ (le_zClosure a).trans (le_sSup (Set.mem_image_of_mem zClosure ha))

/-- **Proposition 4.6 (repaired for compact $z$-elements)**: binary-join closure
of compact $z$-elements implies closure under all nonempty arbitrary joins. -/
theorem isCompactZElement_sSup_of_sup_closed
    (hsup : ∀ ⦃a b : L⦄, IsCompactZElement a → IsCompactZElement b → IsCompactZElement (a ⊔ b))
    {S : Set L} (hSne : S.Nonempty) (hS : ∀ a ∈ S, IsCompactZElement a) :
    IsCompactZElement (sSup S) := by
  classical
  let D : Set L := {x : L | ∃ t : Finset L, t.Nonempty ∧ (↑t : Set L) ⊆ S ∧ x = t.sup id}
  have hDne : D.Nonempty := by
    obtain ⟨a, ha⟩ := hSne
    exact ⟨a, {a}, Finset.singleton_nonempty a, by simpa using ha, by simp⟩
  have hDdir : DirectedOn (· ≤ ·) D := by
    rintro _ ⟨t₁, ht₁ne, ht₁, rfl⟩ _ ⟨t₂, ht₂ne, ht₂, rfl⟩
    refine ⟨(t₁ ∪ t₂).sup id, ⟨t₁ ∪ t₂, ht₁ne.mono Finset.subset_union_left, ?_, rfl⟩,
      Finset.sup_mono Finset.subset_union_left, Finset.sup_mono Finset.subset_union_right⟩
    rw [Finset.coe_union]
    exact Set.union_subset ht₁ ht₂
  have hDz : ∀ x ∈ D, IsCompactZElement x := by
    rintro _ ⟨t, htne, htS, rfl⟩
    induction t using Finset.induction with
    | empty => exact False.elim (Finset.not_nonempty_empty htne)
    | insert a s has ih =>
      rw [Finset.sup_insert, id_eq]
      by_cases hs : s.Nonempty
      · refine hsup (hS a (htS (by simp))) ?_
        exact ih hs (fun b hb ↦ htS (Finset.mem_coe.mpr
          (Finset.mem_insert_of_mem (Finset.mem_coe.mp hb))))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sup_empty, sup_bot_eq]
        exact hS a (htS (by simp))
  have hsSup_eq : sSup S = sSup D := by
    apply le_antisymm
    · refine sSup_le fun a ha ↦ le_sSup ⟨{a}, Finset.singleton_nonempty a,
        by simpa using ha, by simp⟩
    · refine sSup_le ?_
      rintro _ ⟨t, _, htS, rfl⟩
      exact Finset.sup_le fun a ha ↦ le_sSup (htS ha)
  rw [hsSup_eq]
  exact isCompactZElement_sSup_directed hDne hDdir hDz

end ZClosureBasic

section ZClosureMultiplicative

variable {L : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L] [IsIntegral L]

/-- **Proposition 4.4(7)**: for every $a \in L$,
$\sqrt{a} \le \mathrm{c}\ell(a)$. -/
theorem radical_le_zClosure (a : L) : radical a ≤ zClosure a := by
  refine le_sInf fun x ⟨hx, hax⟩ ↦ sSup_le fun y ⟨_, n, hn, hyn⟩ ↦ ?_
  have hle : basicZ (y ^ n) ≤ x := isZElement_iff_basicZ_le.mp hx (hyn.trans hax)
  rw [basicZ_pow y hn] at hle
  exact (le_basicZ y).trans hle

/-- **Proposition 4.4(8)**: in a compactly generated multiplicative lattice,
$\sqrt{\mathrm{c}\ell(a)} = \mathrm{c}\ell(\sqrt{a})$ (and both equal $\mathrm{c}\ell(a)$). -/
theorem radical_zClosure_eq [IsCompactlyGenerated L] (a : L) :
    radical (zClosure a) = zClosure (radical a) := by
  have h1 : zClosure (radical a) ≤ radical (zClosure a) :=
    calc
      zClosure (radical a) ≤ zClosure (zClosure a) := zClosure_mono (radical_le_zClosure a)
      _ = zClosure a := zClosure_zClosure a
      _ ≤ radical (zClosure a) := le_radical (zClosure a)
  have h2 : radical (zClosure a) ≤ zClosure (radical a) :=
    calc
      radical (zClosure a) ≤ zClosure (zClosure a) := radical_le_zClosure (zClosure a)
      _ = zClosure a := zClosure_zClosure a
      _ ≤ zClosure (radical a) := zClosure_mono (le_radical a)
  exact le_antisymm h2 h1

/-- **Proposition 4.4(10)**:
$\mathrm{c}\ell(a b) = \mathrm{c}\ell(a) \wedge \mathrm{c}\ell(b)$. -/
theorem zClosure_mul_eq_inf (a b : L) : zClosure (a * b) = zClosure a ⊓ zClosure b := by
  rw [zClosure_eq_basicZ, zClosure_eq_basicZ, zClosure_eq_basicZ, basicZ_mul_eq_inf]

/-- **Proposition 4.4(10)**:
$\mathrm{c}\ell(a \wedge b) = \mathrm{c}\ell(a) \wedge \mathrm{c}\ell(b)$. -/
theorem zClosure_inf_eq_inf (a b : L) : zClosure (a ⊓ b) = zClosure a ⊓ zClosure b := by
  rw [zClosure_eq_basicZ, zClosure_eq_basicZ, zClosure_eq_basicZ, basicZ_inf_eq_inf]

/-- **Proposition 4.4(10) (combined form)**:
$\mathrm{c}\ell(a b) = \mathrm{c}\ell(a \wedge b) = \mathrm{c}\ell(a) \wedge \mathrm{c}\ell(b)$. -/
theorem zClosure_mul_eq_zClosure_inf (a b : L) : zClosure (a * b) = zClosure (a ⊓ b) := by
  rw [zClosure_mul_eq_inf, zClosure_inf_eq_inf]

/-- **Proposition 4.4(9)**: in an $szi$-multiplicative lattice,
$\mathrm{c}\ell(a b) = \mathrm{c}\ell(a) \mathrm{c}\ell(b)$ for all $a, b \in L$. -/
theorem zClosure_mul_eq_mul_of_isSZI (hszi : IsSZI L) (a b : L) :
    zClosure (a * b) = zClosure a * zClosure b := by
  apply le_antisymm
  · have hprod_z : IsZElement (zClosure a * zClosure b) :=
      mul_isZElement_iff_isSZI.mpr hszi (isZElement_zClosure a) (isZElement_zClosure b)
    exact zClosure_le_of_isZElement hprod_z (mul_le_mul (le_zClosure a) (le_zClosure b))
  · rw [zClosure_mul_eq_inf]
    exact mul_le_inf (zClosure a) (zClosure b)

/-- **Proposition 4.4(13)**: $\mathrm{c}\ell(a^n) = \mathrm{c}\ell(a)$ for
every $n \ge 1$. -/
theorem zClosure_pow (a : L) {n : ℕ} (hn : 0 < n) : zClosure (a ^ n) = zClosure a := by
  rw [zClosure_eq_basicZ, zClosure_eq_basicZ, basicZ_pow a hn]

/-- **Proposition 4.7**: in a compactly generated multiplicative lattice with
compact-product generation, the following four conditions are equivalent:
1. $L$ is a $pz$-multiplicative lattice (every prime element is a $z$-element);
2. every proper semiprime element of $L$ is a $z$-element;
3. $\mathsf{m}_a = \bigwedge \{p \in \mathcal{P}(L) \mid a \le p\}$ for all $a \in L$;
4. $\mathrm{c}\ell(a) = \sqrt{a}$ for all $a \in L$. -/
theorem isPZ_tfae [IsCompactlyGeneratedMul L] :
    List.TFAE [
      IsPZ L,
      ∀ q : L, IsProper q → IsSemiprime q → IsZElement q,
      ∀ a : L, basicZ a = sInf {p : L | IsPrime p ∧ a ≤ p},
      ∀ a : L, zClosure a = radical a
    ] := by
  tfae_have 1 → 2 := by
    intro hpz q _ hq
    have hrad_self : radical q = q := by
      apply le_antisymm _ (le_radical q)
      refine sSup_le fun y ⟨_, n, _, hyn⟩ ↦ ?_
      have hpow2 : ∀ k : ℕ, y ^ (2 ^ k) ≤ q → y ≤ q := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          intro h
          apply ih
          apply hq
          rwa [← pow_mul, ← pow_succ]
      exact hpow2 n ((pow_anti y (Nat.le_of_lt Nat.lt_two_pow_self)).trans hyn)
    have hrad : q = sInf {p : L | IsPrime p ∧ q ≤ p} :=
      hrad_self.symm.trans (radical_eq_sInf_isPrime q)
    rw [hrad]
    exact isZElement_sInf fun p hp ↦ hpz p hp.1
  tfae_have 2 → 3 := by
    intro hsp a
    apply le_antisymm
    · refine le_sInf fun p ⟨hp, hap⟩ ↦ ?_
      exact isZElement_iff_basicZ_le.mp (hsp p hp.1 hp.isSemiprime) hap
    · refine le_sInf fun m ⟨hm, ham⟩ ↦ sInf_le ⟨hm.isPrime, ham⟩
  tfae_have 3 → 4 := by
    intro hma a
    rw [zClosure_eq_basicZ, hma a, radical_eq_sInf_isPrime a]
  tfae_have 4 → 1 := by
    intro hcl p hp
    have hrad_p : radical p = p :=
      le_antisymm (sSup_le fun _ ⟨_, _, _, hyn⟩ ↦ hp.le_of_pow_le hyn) (le_radical p)
    rw [← zClosure_eq_self_iff, hcl p, hrad_p]
  tfae_finish

end ZClosureMultiplicative

section ZClosureNucleus

variable {L : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L] [IsIntegral L]

variable (L) in
/-- The $z$-closure operator $\mathrm{c}\ell$ bundled as a quantic nucleus on $L$ (unconditionally,
since $\mathrm{c}\ell(a)\mathrm{c}\ell(b) \le \mathrm{c}\ell(a) \wedge \mathrm{c}\ell(b) =
\mathrm{c}\ell(a b)$). -/
@[expose] def zClosureQuanticNucleus : QuanticNucleus L where
  toFun := zClosure
  monotone' := zClosure_mono
  le_apply' := le_zClosure
  idempotent' := zClosure_zClosure
  mul_le' a b := by
    rw [zClosure_mul_eq_inf]
    exact mul_le_inf (zClosure a) (zClosure b)

@[simp, grind =]
theorem zClosureQuanticNucleus_apply (a : L) : zClosureQuanticNucleus L a = zClosure a := rfl

/-- **Proposition 4.8**: in any multiplicative lattice (and in particular in an
$szi$-multiplicative lattice), $\mathrm{c}\ell$ satisfies the quantic nucleus identities
$\mathrm{c}\ell(a b) = \mathrm{c}\ell(a \mathrm{c}\ell(b)) = \mathrm{c}\ell(\mathrm{c}\ell(a) b)
= \mathrm{c}\ell(\mathrm{c}\ell(a) \mathrm{c}\ell(b))$. -/
theorem zClosure_mul_identities (a b : L) :
    zClosure (a * b) = zClosure (a * zClosure b) ∧
    zClosure (a * zClosure b) = zClosure (zClosure a * b) ∧
    zClosure (zClosure a * b) = zClosure (zClosure a * zClosure b) := by
  have h1 := (zClosureQuanticNucleus L).map_mul_right a b
  have h2 := (zClosureQuanticNucleus L).map_mul_left a b
  have h3 := (zClosureQuanticNucleus L).map_mul_both a b
  exact ⟨h1.symm, h1.trans h2.symm, h2.trans h3.symm⟩

variable (L) in
/-- The subtype $\mathcal{Z}(L)$ of all $z$-elements of $L$, identified with the fixed points of
`zClosureQuanticNucleus L`. -/
abbrev ZElements := (zClosureQuanticNucleus L).Fixed

namespace ZElements

/-- Construct an element of `ZElements L` from a $z$-element $x \in L$. -/
@[expose] def mkOfIsZElement {x : L} (hx : IsZElement x) : ZElements L :=
  ⟨x, zClosure_eq_self_iff.mpr hx⟩

/-- Underlying lattice element of `mkOfIsZElement`. -/
@[simp, grind =]
theorem mkOfIsZElement_val {x : L} (hx : IsZElement x) : (mkOfIsZElement hx).val = x := rfl

/-- Every element of `ZElements L` is a $z$-element. -/
theorem isZElement_val (x : ZElements L) : IsZElement x.val :=
  zClosure_eq_self_iff.mp x.map_val

/-- **Theorem 4.9 (part 1)**: $\mathcal{Z}(L)$ is an integral multiplicative lattice with
$a \odot b = \mathrm{c}\ell(a b)$. -/
theorem mul_val (x y : ZElements L) : (x * y).val = zClosure (x.val * y.val) := rfl

/-- **Theorem 4.9 (part 2)**: $\mathrm{c}\ell : L \to \mathcal{Z}(L)$ is a surjective
multiplicative lattice homomorphism. -/
@[expose] def zClosureHom : QuantaleHom L (ZElements L) :=
  (zClosureQuanticNucleus L).toFixedHom

/-- Action of `zClosureHom` on underlying elements. -/
@[simp, grind =]
theorem zClosureHom_apply (a : L) : (zClosureHom (L := L) a).val = zClosure a := rfl

/-- Surjectivity of $\mathrm{c}\ell : L \to \mathcal{Z}(L)$. -/
theorem zClosureHom_surjective : Function.Surjective (zClosureHom (L := L)) :=
  (zClosureQuanticNucleus L).toFixedHom_surjective

/-- **Theorem 4.10 (frame structure)**: since $\mathrm{c}\ell(a b) = \mathrm{c}\ell(a) \wedge
\mathrm{c}\ell(b)$, $\mathcal{Z}(L)$ is a frame (`Order.Frame`) with $\odot = \wedge$. -/
scoped instance instFrame : Order.Frame (ZElements L) :=
  QuanticNucleus.Fixed.frameOfLocalic (zClosureQuanticNucleus L) zClosure_mul_eq_inf

/-- On $\mathcal{Z}(L)$, the quotient product $\odot$ coincides with binary meet $\wedge$. -/
theorem mul_eq_inf (x y : ZElements L) : x * y = x ⊓ y :=
  QuanticNucleus.Fixed.mul_eq_inf_of_localic (zClosureQuanticNucleus L) zClosure_mul_eq_inf x y

/-- **Theorem 4.10 (compactness)**: when $\top \in L$ is compact, $\mathcal{Z}(L)$ is a compact
frame (i.e. $\top \in \mathcal{Z}(L)$ is compact). -/
theorem isCompactElement_top (htop : IsCompactElement (⊤ : L)) :
    IsCompactElement (⊤ : ZElements L) :=
  QuanticNucleus.Fixed.isCompactElement_top_of_reflects_top (zClosureQuanticNucleus L) htop
    fun _ h ↦ (zClosure_eq_top_iff htop).mp h

end ZElements

end ZClosureNucleus

end Papers.arxiv_2405_11670
