module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Lairez, Aleksandr Storozhenko,
   "Conway's cosmological theorem and automata theory", arXiv:2409.20341,
   https://arxiv.org/abs/2409.20341, DOI: https://doi.org/10.1080/00029890.2025.2549225.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_20341.CosmoStepEngine

/-!
# Minimal Cosmological DFAs (Day 1, 2, 3, 4, 5)

Exact minimal DFAs `D_n` (`n ∈ {1, 2, 3, 4, 5}`) for the languages `E_n` of Figure 8
in Section 3.3 of `arXiv:2409.20341`.

## Main definitions

- `cosmoDFA_1`: 43-state minimal DFA for `E_1`.
- `cosmoDFA_2`: 138-state minimal DFA for `E_2`.
- `cosmoDFA_3`: 266-state minimal DFA for `E_3`.
- `cosmoDFA_4`: 409-state minimal DFA for `E_4`.
- `cosmoDFA_5`: 534-state minimal DFA for `E_5`.
-/

namespace Papers.arxiv_2409_20341

public section
/-- Exact 43-state minimal DFA `D_1` over `Sym` accepting `E_1` (Figure 8, `n = 1`). -/
@[expose] def cosmoDFA_1 : CompactDFA where
  alphabetSize := 4
  numStates := 43
  start := 0
  deadCode := 1023
  transDepth := 4
  transShift := 2
  transSlotMask := 3
  stateBits := 10
  stateMask := 1023
  transTree :=
    .node
     (.node
      (.node
       (.node
        (.leaf 0x100d0300bffc0a0240801007018050100300801)
        (.leaf 0x101305029ffc13fffffffc0e03fffffc1605c10))
       (.node (.leaf 0x13ff07c05ffc2306418ffc0affc08ffc22ffc21) (.leaf 0)))
      (.node
       (.node
        (.leaf 0x100e06c1affc1306418ffc1605c10ffc160540e)
        (.leaf 0x102706c0e0100e06c2affc23fffff))
       (.node (.leaf 0xffc12090100102706ffffffff09bfffffffffc25) (.leaf 0))))
     (.node
      (.node
       (.node
        (.leaf 0x101305013ffc1204410ffc0e03c0effffffffff)
        (.leaf 0x102305013fffff05ffffffffffc0effc1205c1c))
       (.node (.leaf 0xffc0affc08ffc0dffffffffff083ffffc160901c) (.leaf 0)))
      (.node
       (.node (.leaf 0xffc0a083ff0100d07fffffc1307813ffc160741c) (.leaf 0))
       (.node (.leaf 0xffc1604410fffff08008ffc12ffc1cffc280541a) (.leaf 0))))
  acceptDepth := 0
  acceptTree :=
    .leaf 0x68adc98fbfe

/-- Exact 138-state minimal DFA `D_2` over `Sym` accepting `E_2` (Figure 8, `n = 2`). -/
@[expose] def cosmoDFA_2 : CompactDFA where
  alphabetSize := 4
  numStates := 138
  start := 0
  deadCode := 1023
  transDepth := 6
  transShift := 2
  transSlotMask := 3
  stateBits := 10
  stateMask := 1023
  transTree :=
    let t0 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xffc0d0300bffc0a0240801c0601404ffc0300801)
         (.leaf 0xffc0a11868ffc581f41801c64223ffffc0a21853))
        (.node (.leaf 0xffc12ffc08ffc28ffc32ffc1718418ffc4a12415) (.leaf 0)))
       (.node
        (.node (.leaf 0xffc1710c42fffff0942901fff10440ffc3bffc3f) (.leaf 0))
        (.node (.leaf 0xfffff11bfffffffffc15ffc0affc0801c381c3ff) (.leaf 0)))
    let t1 : NatTree :=
      .node
       (.node
        (.node (.leaf 0x1fff0b42cffc1c0ac2affc26ffc29ffc28ffc27) (.leaf 0))
        (.node (.leaf 0xffc28fffffffc12ffc65ffc0affc65ffc0a17fff) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffffffc55fffff15bffffc1706418fffff13055) (.leaf 0))
        (.node (.leaf 0xfffffffc27ffc7f1fbfffffff0c408ffc7c1f418) (.leaf 0)))
    let t2 : NatTree :=
      .node
       (.node
        (.node (.leaf 0x1fff0781dffc1c06c1affc1706418ffc1705815) (.leaf 0xffc2615053ffc3b18418))
        (.node (.leaf 0x1c64107ffffc0d0dbffffc0a0c7fffffff18fff) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff13bfffffffffc4dfffff1304bffc1cfffff) (.leaf 0))
        (.node (.leaf 0xfffff1e87901fff1e077ffc3b06476ffc3e05875) (.leaf 0)))
    let t3 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff0d3fffffffffc33ffc0affc08fffffffc32) (.leaf 0))
        (.node (.leaf 0xfffff1ac6afffff1a468fffff19c30ffc5b06c1a) (.leaf 0)))
       (.node
        (.node (.leaf 0xffc0d12047ffc0a1181ffffffffc5cffc5b16859) (.leaf 0))
        (.node (.leaf 0xffc1705885ffc2611879ffc2813084ffc3b20c18) (.leaf 0)))
    let t4 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xfffffffffffffff05013ffc1204410fffff03c0e)
         (.leaf 0xfffff1e810ffc3b06418ffc30227ff01c3820bff))
        (.node (.leaf 0xfffffffc62ffc26ffc29fffff17c0801fff0b430) (.leaf 0)))
       (.node
        (.node (.leaf 0xffc4a127fffffff12047fffff11810ffc1c11444) (.leaf 0))
        (.node (.leaf 0xfffff1d073ffc3e05872ffc170f40effc1c1c459) (.leaf 0)))
    let t5 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xffc0dffffffffff0c7ffffc300bffffffff0b81f) (.leaf 0))
        (.node (.leaf 0xffc5814866ffc26fffff01fff107ffffc26fffff) (.leaf 0)))
       (.node
        (.node (.leaf 0xffc5815c18fffff04410fffff03c4bfffff067ff) (.leaf 0))
        (.node (.leaf 0x1c3820815fffff13081ffc7f203fffffffffc29) (.leaf 0)))
    let t6 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xffc26097ff01c2408ffffffff08821fffff0801f) (.leaf 0))
        (.node (.leaf 0x1c3008ffffffff14bfffffffffc4ffffff097ff) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff15053ffc3b1483fffc1714439ffc4a1404f) (.leaf 0))
        (.node (.leaf 0xffc28ffc5cfffff0b868ffc7c0647bffc120c7ff) (.leaf 0)))
    let t7 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xffc3e0f43cffc3b0e83901c380dffffffff0d835) (.leaf 0))
        (.node (.leaf 0xffc171486fffc5b1b844ffc581b442ffc4a1b3ff) (.leaf 0)))
       (.node
        (.node (.leaf 0xffc2813060ffc5bffffffffff17fff01c5e177ff) (.leaf 0))
        (.node (.leaf 0xffc0d21c55ffc1221853ffc580647bffc5b0ac2a) (.leaf 0)))
    .node (.node (.node t0 t1) (.node t2 t3)) (.node (.node t4 t5) (.node t6 t7))
  acceptDepth := 0
  acceptTree :=
    .leaf 0x3b7cbe75df17e658e7391e1b29ef238fbfe

/-- Exact 266-state minimal DFA `D_3` over `Sym` accepting `E_3` (Figure 8, `n = 3`). -/
@[expose] def cosmoDFA_3 : CompactDFA where
  alphabetSize := 4
  numStates := 266
  start := 0
  deadCode := 1023
  transDepth := 7
  transShift := 2
  transSlotMask := 3
  stateBits := 10
  stateMask := 1023
  transTree :=
    let t0 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xfffff02c0affc0902007ffc0601404ffc0300801)
         (.leaf 0xfffffffc6afffffffc64fffff427fffffff3e06e))
        (.node (.leaf 0xffc620506afffff2b8adffc24ffcacffc22ffcab) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff1c7ffffc701bffffffff1b46efffff1b7ff) (.leaf 0))
        (.node (.leaf 0xfffff398e5fffff23ce407cce38ffffffff1740e) (.leaf 0)))
    let t1 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff10c42ffc41fffffffc400fffffffff0f83d) (.leaf 0))
        (.node (.leaf 0xffc102c0c6fffff317ff07cc430ffffffff1a7ff) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff237ffffc18fffffffc8c22ffffffff2280e) (.leaf 0))
        (.node (.leaf 0xfffff39886fffff1b0fafffff208b107cf92f3ff) (.leaf 0)))
    let t2 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff0affffffff0a829fffff0a027ffc1809825) (.leaf 0))
        (.node (.leaf 0xffc62ffc5bfffff2effffffff2ebff07fff2e7ff) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffffffc63ffc62fffffffc09ffc7effc621f47c) (.leaf 0))
        (.node (.leaf 0xfffff3cfff07cbf3cbfffffff3c7ffffcf03bfff) (.leaf 0)))
    let t3 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffffffc5bffc5a16458fffff15c53fffff1583d) (.leaf 0))
        (.node (.leaf 0xffc2205021fffff358d5fffff350d3ffc09ffcc2) (.leaf 0)))
       (.node
        (.node (.leaf 0x7fff26bfffffff0fbfffffffffc52ffc4a05099) (.leaf 0))
        (.node (.leaf 0xfffff40bffffc242abfffffff05452ffc4a40500) (.leaf 0)))
    let t4 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff0701bfffff06819ffc1805c16fffff057ff) (.leaf 0xfffff1d093fffff32c53))
        (.node (.leaf 0xffc240b053ffc10ffcb5fffff2d0b3fffff2c8b1) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffffffc77fffff0c3fffffff1dbff07fff1d7ff) (.leaf 0))
        (.node (.leaf 0xffc09150c6fffff344ecffc403afffffc24360ea) (.leaf 0)))
    let t5 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffffffc52ffc2414450ffc4f1384dfffff1304b) (.leaf 0))
        (.node (.leaf 0xffc4033fffffc09ffc2d07cce337fffffff174cc) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff26097ffc4a053fffffff25895fffff1f494) (.leaf 0))
        (.node (.leaf 0xffc101b3ffffc621f4fdfffff3f3fffffff19cfa) (.leaf 0)))
    let t6 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xffc220d835ffc240d03307c320c7fffffff0c023) (.leaf 0))
        (.node (.leaf 0xfffff0d8c1fffff2a852fffffffc6efffff303ff) (.leaf 0)))
       (.node
        (.node (.leaf 0xffc4a217fffffff1a46efffff21083fffff20865) (.leaf 0))
        (.node (.leaf 0xffc24ffffffffff150afffc703dfffffc09ffcf6) (.leaf 0)))
    let t7 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff19c66fffff0a065ffc24ffc64ffc4fffc63) (.leaf 0))
        (.node (.leaf 0xfffff2c053fffff378ddfffff273fffffff034dc) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff298a5ffc4129088ffc0928c86fffff288a1) (.leaf 0))
        (.node (.leaf 0xfffff36cedfffff053ffffc5a41c58fffff40853) (.leaf 0)))
    let t8 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xfffff05013fffff04811ffc1003c0efffff0340c)
         (.leaf 0xfffff2ecfaffc62ffc6307cbf26bfffffff0b053))
        (.node (.leaf 0xffc100542dffc22fffffffc240b3fffffff2c0af) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff1d3fffffffffc73fffff1cbfffffffffc2d) (.leaf 0))
        (.node (.leaf 0xffc4f050bdfffffffce9fffff228ccffc5a3a0e7) (.leaf 0)))
    let t9 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xffc4a12448fffff11ffffffffffc46fffff11444) (.leaf 0))
        (.node (.leaf 0xffc2432c53ffc10ffccaffc22ffcc9fffff320c7) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff14493fffff2488efffff24490fffff23c8e) (.leaf 0))
        (.node (.leaf 0xfffff2c865ffc10ffc2dffc22ffc63ffcb83efff) (.leaf 0)))
    let t10 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff0bffffffffffc2effc09ffc2dfffff0b3ff) (.leaf 0))
        (.node (.leaf 0x7cbf1ffffffc24ffcbeffc4fffcbd07c702f3ff) (.leaf 0)))
       (.node
        (.node (.leaf 0xffc0920480fffffffc6b07fff1fffffffffffc64) (.leaf 0))
        (.node (.leaf 0xffc6210cf5fffffffcacfffffffcc9fffff3d3ff) (.leaf 0)))
    let t11 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xffc6210c61fffff183ff07c5f17bfffffff1745c) (.leaf 0))
        (.node (.leaf 0xfffff36c86fffff3683dfffff10cd9ffc24360d7) (.leaf 0)))
       (.node
        (.node (.leaf 0xffca027ffffffff2789dfffff27052fffffffc9b) (.leaf 0))
        (.node (.leaf 0xfffffffd06fffff26105ffc8c413fffffff0f903) (.leaf 0)))
    let t12 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xffc24ffc23ffc22ffc21fffff083ff07c1e077ff) (.leaf 0))
        (.node (.leaf 0xfffff1b3ffffcb82dfffffc24fffffffc4a2d899) (.leaf 0)))
       (.node
        (.node (.leaf 0xffc3cffffffffff1efff07c7a1e7fffffffffc78) (.leaf 0))
        (.node (.leaf 0xffc101b052ffc413b888fffff398edffc4fffc21) (.leaf 0)))
    let t13 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff153fffffffffc55fffffffc13fffff15053) (.leaf 0))
        (.node (.leaf 0xfffff260d2fffffffc23fffffffc21fffff344d0) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffffffc53fffff26055fffff03c0efffff057ff) (.leaf 0))
        (.node (.leaf 0xfffff36ce5fffff3fcfaffc4ffffffffcf03fbff) (.leaf 0)))
    let t14 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xffffffffffffc3c0ec3afffff0e438ffc24ffc37) (.leaf 0))
        (.node (.leaf 0xffc102efffffc24ffc78ffc22ffc77ffc09ffcc2) (.leaf 0)))
       (.node
        (.node (.leaf 0xffc4122488ffc0921c86ffc24ffc23ffc4f0d835) (.leaf 0))
        (.node (.leaf 0xffc092efffffc24ffcbeffc22ffcbdfffff3e3ff) (.leaf 0)))
    let t15 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xffc091b3fffffffffc6bffc62ffc6afffff1a468) (.leaf 0))
        (.node (.leaf 0xffc41388e1fffff1f4e0ffca037ffffffff2a853) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff2abfffffff0d8a9fffff2a3ff07c3229fff) (.leaf 0))
        (.node (.leaf 0xfffff3603dfffff36c3807c32423ffffc24ffc52) (.leaf 0)))
    .node
     (.node (.node (.node t0 t1) (.node t2 t3)) (.node (.node t4 t5) (.node t6 t7)))
     (.node (.node (.node t8 t9) (.node t10 t11)) (.node (.node t12 t13) (.node t14 t15)))
  acceptDepth := 1
  acceptTree :=
    .node (.leaf 0x7feddd9dd18de69ef3ef9ad3cc917f2ed7b9ef72fe332503dca70b8aef261dfe) (.leaf 0x1b1)

/-- Exact 409-state minimal DFA `D_4` over `Sym` accepting `E_4` (Figure 8, `n = 4`). -/
@[expose] def cosmoDFA_4 : CompactDFA where
  alphabetSize := 4
  numStates := 409
  start := 0
  deadCode := 1023
  transDepth := 7
  transShift := 2
  transSlotMask := 3
  stateBits := 10
  stateMask := 1023
  transTree :=
    let t0 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xfffff02809fffff02007ffc0601404ffc0300801)
         (.leaf 0xfffff4d7fffffff4d3fffffff4cd32fffff4c530))
        (.node
         (.leaf 0xffcb8ffffffffffffcb7fffffffcb6fffff2d7ff)
         (.leaf 0xffcd612fffffc1d2ffffffcb216bfffffff63bff)))
       (.node
        (.node
         (.leaf 0xfffffffc6dfffffffc6cfffffffc6bffc4f1a869)
         (.leaf 0xfffffffc51fffff56165fffffffd40fffff0c964))
        (.node (.leaf 0xfffff0c8fb020fa12ffffffff0a4f9ffcf8fffff) (.leaf 0)))
    let t1 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xfffff10c42ffc1d10440ffc3f0f83dfffff0f03b)
         (.leaf 0xfffff41442fffff530d4ffd0152d4afffff52548))
        (.node (.leaf 0xffcd6357fffffff1e8d4ffc4734cd2ffc1d34426) (.leaf 0)))
       (.node
        (.node
         (.leaf 0xffc9725bfffffff25430fffff25093fffff24891)
         (.leaf 0xfffff5e979fffff5e3ffffc1dffc91ffc3fffc6c))
        (.node (.leaf 0xfffffffd19fffff317fffffff463fffffffffc91) (.leaf 0)))
    let t2 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0x2025093fffffff08ffffffff08821fffff0801f)
         (.leaf 0xffc1d1dffffffffffd40fffff337fffffff4fcaf))
        (.node
         (.leaf 0xfffffffcc4fffffffcc3ffc4fffffffffff0a4c2)
         (.leaf 0xfffff27c5cfffff43cafffc4fffd98ffd8b5a3ff)))
       (.node
        (.node
         (.leaf 0xfffff20881fffff2007ffffffffc7efffff1f7ff)
         (.leaf 0xfffffffd70ffc4c5bffffffff4a932fffffffd30))
        (.node (.leaf 0xfffff43d0efffff4350cfffffffd0bfffffffd0a) (.leaf 0)))
    let t3 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xfffff16ffffffff16bfffffffffc59ffc4fffc58)
         (.leaf 0xfffff56959fffff56157fffff55955fffff553ff))
        (.node (.leaf 0xfffff030e6fffff397fffffff390e3fffff1bc26) (.leaf 0)))
       (.node
        (.node
         (.leaf 0xfffff2208efffff2a4a8ffc4f29c58fffff128a6)
         (.leaf 0xfffff0c983fffff60bfffffff10fffffc33607ff))
        (.node (.leaf 0x2125357ffffc1d2c3fffffffffd1cfffffffc50) (.leaf 0)))
    let t4 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xffc1805ffffffff05815fffff05013ffffffffff)
         (.leaf 0xfffffffd3bfffff1a93affcb34e7ffffc1dffd27))
        (.node
         (.leaf 0xfffff2ffffffc1dffcbeffc1bffcbdfffff2f3ff)
         (.leaf 0xffd9364916fffff1dc26fffff17d91fffff2b590)))
       (.node
        (.node
         (.leaf 0xfffff1dffffffffffc76ffc4f0c875fffff1d3ff)
         (.leaf 0xfffff5b530fffff5b10cffc1dffd6bffc3fffd6a))
        (.node (.leaf 0xffc3f29c58fffff41504fffff40d02ffd01400ff) (.leaf 0)))
    let t5 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xffc3fffc50ffc4fffc4efffff137ff0204c12fff)
         (.leaf 0xffd515412cfffff03879ffd0153cd2fffffffc26))
        (.node (.leaf 0xfffff374dcfffff36c79fffffffcc3fffffffcda) (.leaf 0)))
       (.node
        (.node
         (.leaf 0xfffff0c8a3fffff28bff020a1283fffffff27c9e)
         (.leaf 0xfffff2b57dffcf822ffffffffffd7cfffff1dcf0))
        (.node (.leaf 0xfffff483ffffc0f47ffffffffffd1efffffffd1d) (.leaf 0)))
    let t6 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xffc34fffffffc330cbfffffff0c430ffc2f0b82d)
         (.leaf 0xfffff50cf0fffff0c7ffffc3a38bfffffffffc91))
        (.node (.leaf 0xfffff33473fffff330cbfffff328c9020c831fff) (.leaf 0xffc3a517ff)))
       (.node
        (.node
         (.leaf 0xfffff1288dfffff1dffffffffffc8cfffff22fff)
         (.leaf 0xfffffffc58ffc1dffd75ffc1bffd19fffff5d3ff))
        (.node (.leaf 0xffc1dfffffffc4c44ffffffff448f0ffd110cbff) (.leaf 0)))
    let t7 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xfffffffc63fffff18bfffffff187fffffff183ff)
         (.leaf 0xfffff587ff0212937bfffffff36d60fffff0a55f))
        (.node (.leaf 0xfffff3d0f3ffc3a3cbfffffff3c4f0fffff3bcee) (.leaf 0)))
       (.node
        (.node
         (.leaf 0xfffff2c042ffc1dffc1cffc1bffffffffff168af)
         (.leaf 0xfffff627fffffffffd88fffffffd6afffffffd69))
        (.node (.leaf 0xffcb8463ffffc9b4b52c0212b023fffffff4abff) (.leaf 0)))
    let t8 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xfffff04bfffffff04410ffc0f0380dfffff0300b)
         (.leaf 0xfffffffd38fffffffd37fffffffc6dfffffffd36))
        (.node
         (.leaf 0x23ff177fffffffffcbbffc4fffcbafffff2e7ff)
         (.leaf 0xfffff1dc59ffc4f38858fffffffd8f0212b177ff)))
       (.node
        (.node
         (.leaf 0xfffff15c73fffff1c871fffff1c052fffff1bc6e)
         (.leaf 0xfffffffd69020a15a3fffffff2c3ffffd6759bff))
        (.node (.leaf 0xfffff36c9cfffff3f8fdfffff1bcf0ffc973f3ff) (.leaf 0)))
    let t9 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xfffff12849fffffffc48ffc4711845fffff11026)
         (.leaf 0xfffff2b54efffff53079ffc9b53499fffff23ce3))
        (.node (.leaf 0xfffff367fffffffffcd8fffff35fffffc1dfffff) (.leaf 0)))
       (.node
        (.node
         (.leaf 0xfffff2749cffc9b26899fffff113fffffff1a898)
         (.leaf 0xfffff5ecdcfffff36cd4fffff12fffffd672abff))
        (.node (.leaf 0xfffffffd1cfffff46ffffffff46bfffffffffcc1) (.leaf 0)))
    let t10 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xfffff0b02bffc1dffc2affc1b0a428ffc0f09c26)
         (.leaf 0xfffff2c7fffffffffd42ffc1d17c2afffff50426))
        (.node
         (.leaf 0xfffff31bffffcb2317fffffffffc59fffffffc64)
         (.leaf 0xffcb2ffc91ffc4fffc6c0212512fffffc0f16bff)))
       (.node
        (.node
         (.leaf 0xfffff22889fffff22087fffff21885fffff21083)
         (.leaf 0xfffff023fffffffffd73ffc4fffd72fffff5c7ff))
        (.node (.leaf 0xffc0fffc91ffc34440eefffff1dc91ffc3ffffff) (.leaf 0)))
    let t11 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xfffff17ffffffff17bfffffff177fffffff16c5c)
         (.leaf 0xffd5e577ffffc33573fffffff0c55bfffff50fff))
        (.node (.leaf 0xfffff3b4ecffceb3abfffffff3a4e8fffff39fff) (.leaf 0)))
       (.node
        (.node
         (.leaf 0xfffffffcaefffff2b4acffcab2abffffc0ffffff)
         (.leaf 0xfffff61d86fffff1bd85fffff0a584fffff1288d))
        (.node (.leaf 0x21294a3ffffc1dffd27ffc1bffcc0fffff49bff) (.leaf 0)))
    let t12 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xfffff07bffffc1dffc1cffc1bffc1afffff067ff)
         (.leaf 0xfffff2a442fffff29ffffffffffd3efffff4f53c))
        (.node
         (.leaf 0xfffffffcc1023ff023fffffffffcc0ffc4c12fff)
         (.leaf 0xfffff65ffffffffffd96fffff3d195ffc33653ff)))
       (.node
        (.node
         (.leaf 0xffc7cfffffffc3a1effffffff1e879ffc341e3ff)
         (.leaf 0xfffff08d30ffcdf4a3fffffff4fd0effc1dffd6e))
        (.node (.leaf 0xfffffffcbdfffffffd09fffff420f5ffc1d41d06) (.leaf 0)))
    let t13 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xfffff15c56fffff15454fffff14c52ffc1dffc51)
         (.leaf 0xfffff50d53fffffffd52fffff1690efffff434c9))
        (.node (.leaf 0xfffff38bfffffffffce1fffff383ffffcdf37bff) (.leaf 0)))
       (.node
        (.node
         (.leaf 0xfffffffc51fffffffca5fffff0c883fffff293ff)
         (.leaf 0xfffff1dc42fffffffd80fffff5fc85fffff5057e))
        (.node (.leaf 0xfffff493fffffff48ffffffff48bff0212131fff) (.leaf 0)))
    let t14 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xffc3a0e438fffff0dffffffff0dbfffffffffc35)
         (.leaf 0xfffff51cf0fffff1a946ffc97517fffffff0c944))
        (.node (.leaf 0xfffff340cffffff0a487ffc1dffcceffc1bffc50) (.leaf 0)))
       (.node
        (.node
         (.leaf 0xfffffffc90fffff23ffffffffffc42fffff0a48e)
         (.leaf 0x212b463ffffc345dffffffff5d842ffc1d16bff))
        (.node (.leaf 0xffd1704916fffffffcf0fffff45479fffff453ff) (.leaf 0)))
    let t15 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xffc68ffffffffff19fff02066197fffffffffc64)
         (.leaf 0xfffff41ce3fffffffc1afffff58ffffffff58bff))
        (.node (.leaf 0xfffffffc42fffff1a8f7ffc9738bfffffff3d8f5) (.leaf 0)))
       (.node
        (.node
         (.leaf 0xfffff2d3ffffcb32abffffcb2ffffffffff2c41c)
         (.leaf 0xfffffffd8dfffffffd8cffd8b62bffffcb359bff))
        (.node (.leaf 0xfffff4bd0cffc1dffd2effc3fffc58ffc0f317ff) (.leaf 0)))
    .node
     (.node (.node (.node t0 t1) (.node t2 t3)) (.node (.node t4 t5) (.node t6 t7)))
     (.node (.node (.node t8 t9) (.node t10 t11)) (.node (.node t12 t13) (.node t14 t15)))
  acceptDepth := 1
  acceptTree :=
    .node
     (.leaf 0x95465e40f1e86ddb6dda8e13efd18040fd7bab7db9de5acb2502e03385bb0ffe)
     (.leaf 0x19c7d4694ad9fd67043bc9513ddafab7b9f7687)

/-- Exact 534-state minimal DFA `D_5` over `Sym` accepting `E_5` (Figure 8, `n = 5`). -/
@[expose] def cosmoDFA_5 : CompactDFA where
  alphabetSize := 4
  numStates := 534
  start := 0
  deadCode := 1023
  transDepth := 8
  transShift := 2
  transSlotMask := 3
  stateBits := 10
  stateMask := 1023
  transTree :=
    let t0 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xfffff02809fffff02007ffc0601404ffc0300801)
         (.leaf 0xfffff827ffffcad487ffffd33023fffffff24c76))
        (.node (.leaf 0xfffff503fffffffffd3ffffffffd3efffff4f7ff) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffffffcbdfffffffcbcffc46ffffffffffffcbb) (.leaf 0))
        (.node (.leaf 0xfffff6a7ffffca4fffff021a863bffffda74e3ff) (.leaf 0)))
    let t1 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff1b3fffffffffc6bffc451a869fffff1a3ff) (.leaf 0))
        (.node (.leaf 0xfffff5e7fffffff5e3fffffff5dffffffffffd76) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffffffcfffffff33fffffc89ffcfefffffffc22) (.leaf 0))
        (.node (.leaf 0xffddeffffffffff777ffffc45ffc5dfffff773ff) (.leaf 0)))
    let t2 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff10841fffffffc40ffc3f0f83dfffff0f03b) (.leaf 0))
        (.node (.leaf 0xfffffffd5affc6e467fffffffffc2bfffff567ff) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff37bfffffffffcddfffffffcdcfffff36fff) (.leaf 0))
        (.node (.leaf 0xfffffffc08fffffffdc5fffff7107cfffffffdc3) (.leaf 0)))
    let t3 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff1fc9afffff26498fffffffc97fffffffc96) (.leaf 0))
        (.node (.leaf 0xfffffffd97fffff65995fffff65193fffff64991) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffffffc2bffd200451ffffffffc22fffff47bff) (.leaf 0))
        (.node (.leaf 0xfffff7cdf2fffff6903bffce26abffffcad5dfff) (.leaf 0)))
    let t4 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xffc0e08c22ffc21083fffffff07ffffffff0781d)
         (.leaf 0xffdc25cfffffcad4e3fffffff32184ffd163e7ff))
        (.node (.leaf 0xfffffffc39fffff53ffffffffffd4efffffffd4d) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff343ffffcb210ffffffff33c2bffcce334cc) (.leaf 0))
        (.node (.leaf 0xfffff6dffffffff0e9b6fffff6d5b4fffff29db3) (.leaf 0)))
    let t5 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff21083fffff20881fffffffc80fffff1fc7c) (.leaf 0))
        (.node (.leaf 0xfffff29d85fffff14184fffff13d83fffff24d82) (.leaf 0)))
       (.node
        (.node (.leaf 0xffd0efffffffca3ffd0dfffff433fffffff20bff) (.leaf 0))
        (.node (.leaf 0xfffff1b03bfffff7a47cfffff7a3fffffff79fff) (.leaf 0)))
    let t6 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffffffc55fffff153fffffff14ffffffff14bff) (.leaf 0))
        (.node (.leaf 0xffd6b5a969fffffffd68fffff59fffffd664d965) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff3cbfffffff3c4f0fffff0d8efffcee3b7ff) (.leaf 0))
        (.node (.leaf 0xffce274ffffffff7490afffff5b906fffff30995) (.leaf 0)))
    let t7 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff2bffffffff2bbffffcadffffffffff2b3ff) (.leaf 0))
        (.node (.leaf 0xffccb297fffffffffda0fffffffd9ffffff67bff) (.leaf 0)))
       (.node
        (.node (.leaf 0xffccb2a7fffffffffd2efffff4b7fffffff4b3ff) (.leaf 0))
        (.node (.leaf 0xfffffffdfdffc45ffc9bffdab387fffffff7f3ff) (.leaf 0)))
    let t8 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xffc1705bfffffff05414fffff04c12ffffffffff)
         (.leaf 0xfffffffe10fffffffe0ffffff0ea0e02155023ff))
        (.node (.leaf 0xfffffffc7afffff5209ffffff51c39fffff51bff) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff314c4fffffffcc3fffff30bff020c1023ff) (.leaf 0))
        (.node (.leaf 0xfffffffd97fffff4ebfffffff225adfffff66993) (.leaf 0)))
    let t9 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff1e478fffff1dc76fffff1d474fffff1cc72) (.leaf 0))
        (.node (.leaf 0xfffff387ffffd20ffffffffff5fffffffff5fbff) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff417fffffffffd04fffffffd03fffff3d87c) (.leaf 0))
        (.node (.leaf 0xfffff5b9e4fffff78ffffffff78bff020fa4ebff) (.leaf 0)))
    let t10 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xffc45ffffffffff1344cfffff12c4afffff12448) (.leaf 0))
        (.node (.leaf 0xffd6258560fffff57d5efffff32822fffff29d5d) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff398e5fffff0b02bfffffffc3bfffffffce4) (.leaf 0))
        (.node (.leaf 0xffc70741cffffffffc3bfffff73bffffdcd731cb) (.leaf 0)))
    let t11 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff29ca6fffff297ffffca4fffffffca3fffff) (.leaf 0))
        (.node (.leaf 0xfffff65bfffffff66bfffffff4ed99ffd342dbff) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffffffc44fffffffd27fffff49bfffffff497ff) (.leaf 0))
        (.node (.leaf 0xffcd1297fffffffffdf8fffffffdf7fffff1b039) (.leaf 0)))
    let t12 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xffc320c430fffff0bfffffc2e0b7fffffff0b02b) (.leaf 0))
        (.node (.leaf 0x21552dbfffffff553fffffff303fffffffffd53) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff35ffffffffffcd6fffff357fffffff353ff) (.leaf 0))
        (.node (.leaf 0xfffff6f7fffffff6f3fffffff6d47efffffffdbb) (.leaf 0)))
    let t13 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff247ff0209023ffffffff23bffffc8d2308b) (.leaf 0))
        (.node (.leaf 0x218d023ff0218c023fffffff62ffffffff5118a) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff4607cfffff24d17ffd16457fffffff453ff) (.leaf 0))
        (.node (.leaf 0xfffff1a876fffffffdc1fffffffdeefffff7b5ec) (.leaf 0)))
    let t14 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffffffc5ffffffffc5efffffffc5dfffffffc5c) (.leaf 0))
        (.node (.leaf 0xfffffffd71fffff32bffffc705c16ffffffffc81) (.leaf 0)))
       (.node
        (.node (.leaf 0x20fa3e7fffffffffcf8fffff224f7ffc89fffff) (.leaf 0))
        (.node (.leaf 0xfffff76bffffcc1023fffffffffdd9fffffffdd8) (.leaf 0)))
    let t15 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff2dffffffff2dbfffffffffcb5ffc45ffcb4) (.leaf 0))
        (.node (.leaf 0xffd741abfffffff109a3fffff68bfffffffffd23) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff4e3ffffd374d935fffff20bffffd34fffff) (.leaf 0))
        (.node (.leaf 0xfffff18422fffff813ffffc893c603fffffffe02) (.leaf 0)))
    let t16 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xfffff047fffffff0400fffc0effc0dfffff0300b)
         (.leaf 0xfffffffe0dffe0c3e7fffffffffe0bfffffffe0a))
        (.node (.leaf 0xfffffffd45fffff51143fffff50bfffffffffd41) (.leaf 0)))
       (.node
        (.node (.leaf 0xffca3303fffffffffcbffffffffc9bfffffffcbe) (.leaf 0))
        (.node (.leaf 0xfffff41d91fffffffdacffdab6abfffffff2249f) (.leaf 0)))
    let t17 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffffffc71ffc70fffffffc6ffffffffc6e1b7ff) (.leaf 0))
        (.node (.leaf 0xfffffffd7dfffff5f3fffffffffd7bfffff5ebff) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff4084effc45273fffffff0e901fffff3a500) (.leaf 0))
        (.node (.leaf 0xfffff29de1fffff0b4d3fffffffde0fffffffddf) (.leaf 0)))
    let t18 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffffffc47ffc46ffc40ffc45ffc44023ff10fff) (.leaf 0))
        (.node (.leaf 0xfffff1a95cfffff55885fffff187fffffff2255b) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff38fffffce2387fffffff32bfffffff380df) (.leaf 0))
        (.node (.leaf 0xfffff729c9fffffffdc8fffffffdc7fffffffdc6) (.leaf 0)))
    let t19 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff288a1fffff2809ffffff2789dffc452709b) (.leaf 0))
        (.node (.leaf 0xfffffffd98fffff3210afffff41d6dffca44e3ff) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffffffd24fffffffd23fffffffd22fffff487ff) (.leaf 0))
        (.node (.leaf 0xfffff7d839fffff7d4a1fffff27839fffff701f4) (.leaf 0)))
    let t20 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xffc2a0a428fffff09c26fffffffc25fffffffc24) (.leaf 0xffd4affc5dfffffffe15))
        (.node (.leaf 0xffcb2487ffffd52547ffffccb20bfffffffffd50) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffffffcd3fffff34bffffcd1fffffffccbfffff) (.leaf 0))
        (.node (.leaf 0xfffff225bafffff6e4e5fffff5109ffffff6e02b) (.leaf 0)))
    let t21 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff22bfffffff22488ffc6e21ffffffff21885) (.leaf 0))
        (.node (.leaf 0xfffffffd89fffffffcbfffd6262187fffff6182b) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff44fffffd121abfffffff44510fffff43fff) (.leaf 0))
        (.node (.leaf 0xfffff0ebffffd747affffffff1fc7cfffff7abff) (.leaf 0)))
    let t22 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xffc4516c5afffff167ff0205815ffffffffffc56) (.leaf 0))
        (.node (.leaf 0xfffff1410afffff13d08fffff5b96dffc6f5a96c) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff3d87cfffffffc39fffff3d4f4ffc6e3cfff) (.leaf 0))
        (.node (.leaf 0xfffff75ffffffffffdd6fffff757fffffff753ff) (.leaf 0)))
    let t23 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff2cfffffcb2ffffffffffffcb1fffffffcb0) (.leaf 0))
        (.node (.leaf 0xfffffffd0dffc46ffc5dffcc1487fffffff687ff) (.leaf 0)))
       (.node
        (.node (.leaf 0xffd332dbfffffffffd32fffff4c7ff021304bfff) (.leaf 0))
        (.node (.leaf 0xfffff22601fffffffe00fffffffdfffffff7fbff) (.leaf 0)))
    let t24 : NatTree :=
      .node
       (.node
        (.node
         (.leaf 0xfffff0701bfffff06bfffffffffc19fffff063ff)
         (.leaf 0xfffff853fffffffffe13fffffffe12ffe11544fe))
        (.node (.leaf 0xfffffffd4cfffff0314bffd4affffffffff527ff) (.leaf 0)))
       (.node
        (.node (.leaf 0xffccb3283bfffffffcc9fffff32066fffff31cc6) (.leaf 0))
        (.node (.leaf 0xffdb2335b1fffff32822ffdb06b965ffdaf6b935) (.leaf 0)))
    let t25 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff1b3fffffffffc7efffff1f47cfffff1ec7a) (.leaf 0))
        (.node (.leaf 0xfffff4607cfffff29d81ffd1a1b7fffffff1a980) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffffffd0bfffff1350afffff42508fffff41d06) (.leaf 0))
        (.node (.leaf 0xfffffffd9dfffff187fffffff7990afffff79508) (.leaf 0)))
    let t26 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff147fffffff143fffffff13ffffffffffc4e) (.leaf 0))
        (.node (.leaf 0xfffff2082bfffff1a964fffff58ffffffff0e839) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff3b0ebfffff3abfffffff3a4e8fffff39ce5) (.leaf 0))
        (.node (.leaf 0xfffffffd95fffffffd93ffcc110ffffffffffdd1) (.leaf 0)))
    let t27 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff2affffffff2abfffffff2a7fffffffffca8) (.leaf 0))
        (.node (.leaf 0xfffff3859dfffffffd9cfffffffd9bfffffffd99) (.leaf 0)))
       (.node
        (.node (.leaf 0x212b023fffffff4abffffcd14a7fffffffffd28) (.leaf 0))
        (.node (.leaf 0xfffff7efff0218c2dbfffffff7ebffffdf910fff) (.leaf 0)))
    let t28 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff0e839fffff0e037fffff0d835fffff0d033) (.leaf 0))
        (.node (.leaf 0xfffffffd58fffff55c2bfffff0e83bfffff55bff) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff023fffffffffcdafffffffcd9fffff363ff) (.leaf 0))
        (.node (.leaf 0xffdc21abfffffff0e1c1fffff701bffffffffdbe) (.leaf 0)))
    let t29 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff257fffffff0b7fffffff253fffffff24c92) (.leaf 0))
        (.node (.leaf 0xfffffffd90ffc45ffc080218f63bffffca45dfff) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff477fffffff473fffffff2251bffd1a467ff) (.leaf 0))
        (.node (.leaf 0xfffff29df1fffff7c1effffff109a3fffff7107c) (.leaf 0)))
    let t30 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffff19c66fffff19464fffff18c62fffff18460) (.leaf 0))
        (.node (.leaf 0xfffff22575ffd745cffffffff5cbffffcd1ffc81) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffffffcfdfffff29cfcffc89253fffffffffcfb) (.leaf 0))
        (.node (.leaf 0xfffff3e7ffffc2effffffffff09ffffffffffddb) (.leaf 0)))
    let t31 : NatTree :=
      .node
       (.node
        (.node (.leaf 0xfffffffcbafffff10ffffffffffcb9fffffffcb8) (.leaf 0))
        (.node (.leaf 0xfffffffda6fffff695a3fffff0b4e4fffff693ff) (.leaf 0)))
       (.node
        (.node (.leaf 0xfffff4f3fffffff4efffffd164ebffffd39387ff) (.leaf 0))
        (.node (.leaf 0xfffff22608fffff81ffffffff22606fffff815f2) (.leaf 0)))
    .node
     (.node
      (.node (.node (.node t0 t1) (.node t2 t3)) (.node (.node t4 t5) (.node t6 t7)))
      (.node (.node (.node t8 t9) (.node t10 t11)) (.node (.node t12 t13) (.node t14 t15))))
     (.node
      (.node (.node (.node t16 t17) (.node t18 t19)) (.node (.node t20 t21) (.node t22 t23)))
      (.node (.node (.node t24 t25) (.node t26 t27)) (.node (.node t28 t29) (.node t30 t31))))
  acceptDepth := 2
  acceptTree :=
    .node
     (.node
      (.leaf 0x60c30061454616261775c1049b1908002058bdc51a7379ac1a407033acd8bfc)
      (.leaf 0x183221))
     (.node (.leaf 0x4b580954ed5c30e071144d83aa67f108ab88480e03fbf0097f59dda7207245c5) (.leaf 0))

end

end Papers.arxiv_2409_20341
