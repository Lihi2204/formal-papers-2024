module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Hilgart, Volker Ziegler, "On the
   unique solvability of the simultaneous Pell equations $x^2-ay^2 = 1$ and $z^2-bx^2 = 1$",
   arXiv:2406.06191 (v1), https://arxiv.org/abs/2406.06191v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2406_06191.CertDefs

/-!
# Algorithm 1 Kernel-Checked Certificate Part 25 (`5570 ≤ b ≤ 5889`)

Kernel-verified (`by decide`, zero `native_decide`) Algorithm 1 range-search certificates for
`5570 ≤ b ≤ 5889`.
-/

@[expose] public section

namespace Papers.arxiv_2406_06191

private def certChunk_087 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 5570 (packHex 0 [
                0x400000,
                0xac99062f012e3e8b11289050ba0bc4060cc47040,
                0x2b50970c7f0db44580000d818400026975a9b5594286d6]))
              (.leaf 5571 (packHex 0 [
                0x8000000000000249716f2925,
                0x270e5d6f8367865069a03aa4a381000475411ee3767b1c3c])))
            (.node
              (.leaf 5572 (packHex 0 [
                0xa000000000001a0efb446af0707c8f,
                0xe60371e2642f40269c48e10000000000000000a864e50204,
                0xc8532f7ce2408000200b0c0c00a3d0d634cd52fb2e08000d,
                0x48406002af714741fb605f3141050006124ba89af2ed3d4c]))
              (.leaf 5573 0x2000509160231ea83e132)))
          (.node
            (.node
              (.leaf 5574 0xfa78a81c8ae12f274)
              (.leaf 5575 (packHex 0 [
                0x1c000000000000758fd6b5526268e9cbe696e43,
                0xc043e02c84e1c30000000000000002dc2e41e25f8a29ceb8,
                0xf78140005d171828411fd9e67653295f87d005e000c2a142,
                0x4fe1115dcdc18c93fd0000cb88100020a745d725f00ebf,
                0x8820800a4f75e4c6588fb087808700021d7bd27a44f8acd0])))
            (.node
              (.leaf 5576 (packHex 0 [
                0x80000000000000,
                0x91298482c8eb10c6f5b32c616015d00aa568e0c18b95fcec,
                0xb802f6c3ba002e0005d18a0800269b938207b8176c100001,
                0x943040005f48d51baf37a43640840004aa9ca59ceffcc756]))
              (.leaf 5577 (packHex 0 [
                0x20,
                0x3efe2bc321615ea2d800070620100024df625c692e7da6a])))))
        (.node
          (.node
            (.node
              (.leaf 5578 (packHex 0 [
                0x20000000000000025954d4,
                0x6762f9bd41d9b0f03c2016f5430200032bf76f9fbe5b9216]))
              (.leaf 5579 (packHex 0 [
                0x200000,
                0xc4f74f5721f25119e51aa9b0fa11dc0c1f107020,
                0xd7cf9ca55226832ec0001321820004becb7601f69ecd6e])))
            (.node
              (.leaf 5580 (packHex 0 [
                0xc00000000000000552da97231a,
                0x1b58a52587c0b58039818c080069e8431005532429b00007,
                0x5040400042f53eb67a8f601d4083000294db0aaf6752e166]))
              (.leaf 5581 0x25dca0e43ddb43c76)))
          (.node
            (.node
              (.leaf 5582 (packHex 0 [
                0x1000000000000005005e36,
                0x9448d131c5cb0f703ec0189423010008face6f58e778bf3e]))
              (.leaf 5583 (packHex 0 [
                0x20,
                0x1388ebc630ef563d4c0008bc201000432f80072e44941a0])))
            (.node
              (.leaf 5584 (packHex 0 [
                0x400,
                0x157f53f5ef339c246d4d2a2088403864c6020,
                0x2e29e5902b835d9e740000a41820003719232fe6ad22658]))
              (.leaf 5585 (packHex 0 [
                0x100000000000005cd31386299,
                0xff00002ddcad87307f8050242382000251b1478e600264f0]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 5586 (packHex 0 [
                0x200000,
                0x1815523bbc9cb55ed0eaf23d91741f0c1e725c8020,
                0x6dd2747a5d4ae36b00001e61820005ff844085fdae09d6]))
              (.leaf 5587 0x2f67ff7150c4b30b2))
            (.node
              (.leaf 5588 (packHex 0 [
                0x200000,
                0x23015d4bc1ee80900967aa136721e3488491ef48020,
                0xfca68df0d0b1abfac0002f21820004388bbe97059b9640]))
              (.leaf 5589 (packHex 0 [
                0x140000,
                0x9a705f6ec77ce8c0f464303d8c850cd0118b802020,
                0x751ac2c4a1b74237fb1bce81dc00b3f2181,
                0x81135dc84a34a0e0ef0b00039a880c007ba7d0488de8feb8,
                0x82040000c23c55d1b6ae702408500077ac03fa69f7feed6]))))
          (.node
            (.node
              (.leaf 5590 (packHex 0 [
                0x124bba,
                0x4a68ab3bfe73f46013c003990281000341c4a9d974a12642]))
              (.leaf 5591 0x2548ee190002c1abe))
            (.node
              (.leaf 5592 (packHex 0 [
                0x300000000001a5e8a046c8a1951854032,
                0x7c5721433644680508049a9bb9d97f1a93e51cdc020c0054,
                0x88502001740565cc30b0adfb41030004c2b950709b92ca58]))
              (.leaf 5593 0x20e1df9a25d99d9d2))))
        (.node
          (.node
            (.node
              (.leaf 5594 0x1000696bf94ee2a021760)
              (.leaf 5595 (packHex 0 [
                0xe00000000000685856cc32d316790d450310a3244590499,
                0x2890180000000000000a11b70ffe0889c2fd558a14270250,
                0x1035b1c2a7a456e431526b089bb5009d001c921420008e1,
                0x1a95cff0285bcb000192881001034952f34318d580880001,
                0x60308001b280e2a94f605dd1c08700025df427c1b7f881d0])))
            (.node
              (.leaf 5596 0x4f71523d23594d756)
              (.leaf 5597 0x40003872317e25d2cefda)))
          (.node
            (.node
              (.leaf 5598 (packHex 0 [
                0x200000,
                0x1657398df6a7885cf83e128b77206317842282c8020,
                0xc165ccbdfc401152c0002cc18200023d4c98d47698f298]))
              (.leaf 5599 0x6bfc36b818ac75ed2))
            (.node
              (.leaf 5600 (packHex 0 [
                0xe00000000001acc4985468061a9b10b2f669a3c859d870a,
                0xee101800000000000021847514018311dfbdfbbfbc2d82e2,
                0x175c01c2d0e61ea90117bbefbc1300bd0026bd1420017c9,
                0xc0d06bacdc53bc00020188100045f899173a9c8f85a00001,
                0xa830800147d6b91f50325b0a408700d3a2aefc95fc3d335e]))
              (.leaf 5601 0x27d75b6cdc146d532))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 5602 0x68edccfaa6c1c30e0)
              (.leaf 5603 (packHex 0 [
                0x200000,
                0xbd6e51f8f905d15f1c4327c5186212821f7648020,
                0x543362cfb3fd0d13c400020018200045c24e4fd3cb100da])))
            (.node
              (.leaf 5604 0xae48b04e8a22ea17a)
              (.leaf 5605 (packHex 0 [
                0x600000,
                0x20abc3d5333afd9f6752d37f0de0f140921ac7060,
                0x117c7120408d2c033000010a18700087f91e7bd3e4ab796]))))
          (.node
            (.node
              (.leaf 5606 0x2bd7311a66c2b5f88)
              (.leaf 5607 (packHex 0 [
                0x60000000000001e54f6916807444b,
                0xf498a7c21e42238168dc0e080183641bd8a6d467a1d80018,
                0xe4402001b820dd5cf3ad1e0d40830002efc8916cc65bd5de])))
            (.node
              (.leaf 5608 0x1002658ebc2a3d55bb666)
              (.leaf 5609 0x22981989fd7964e8a))))
        (.node
          (.node
            (.node
              (.leaf 5610 (packHex 0 [
                0x180000000000,
                0x1a8f0db36d3b381dde8051d04470553040fbe1c28000000,
                0x80c998e073e0daa65d854813b005ade18200ec13,
                0xfc19db20a0ff0b0003f8880c00784f7431d9ab09fdb00002,
                0xc430600252eb5cfb10dedc2401060002d22e9c49196cb098]))
              (.leaf 5611 (packHex 0 [
                0x4d0faf350cb89adc0e39802f00099,
                0xd0502001dfc1288d96375a01010200783dbbb883671d5274])))
            (.node
              (.leaf 5612 (packHex 0 [
                0x400000,
                0xe9c0a48e3c1eae04c96d2a48b1e82d70396a7c8040,
                0x3f6e389cf49f808c2400029c18400115a9a2dd0a8c099e6]))
              (.leaf 5613 (packHex 0 [
                0x600000,
                0x18f859735bcb4e80153fa92331581bd81965488060,
                0xae9be36d3859c9a54c0001bc1860004579f72db1ec6527e]))))
          (.node
            (.node
              (.leaf 5614 (packHex 0 [
                0x200000,
                0x26c9c36bdf286c5a33af0709e09640426fc7020,
                0x130566e67be5e7ddfc0000b2182000240cd8e3064aab458]))
              (.leaf 5615 (packHex 0 [
                0xc00000000000d7e,
                0xbb8a699d6592e3498992e232445584929410140000000000,
                0x27c091c73ae942b8f2c196c0ed00595b8c10131064576,
                0xb3f52b308280328006d20a0c00664ba2a20aada8d9900004,
                0x28306000ccfae3b8a7ed155f0106000319b06735c16058d2])))
            (.node
              (.leaf 5616 (packHex 0 [
                0x800000000000eb9837d9297fe632ce,
                0x96804fe3704eb05a55f900c0000000000000006b3b28a995,
                0xb7a0f6203dc078001ceb0c08002f8d5462fdf302f2c80004,
                0xa03040010e39e45184c26d4e408400284dca43f4f81172ba]))
              (.leaf 5617 0x10004e80dcab82bd85486)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 5618 (packHex 0 [
                0x1000000000012e43e3452385d,
                0xeb77883a9aaf8f2166c1c170a402000a7fc9dc7cff5a605e]))
              (.leaf 5619 (packHex 0 [
                0xa0000000000000,
                0xaa9d22956821184aa90abfe18018b00d1740e11cdf6a7e50,
                0xc53abd327c804c000d7b8a0c000bc1738fb5ad0b64900006,
                0xf0406001a26265d76dda7fd64105000469566da54e1d849a])))
            (.node
              (.leaf 5620 (packHex 0 [
                0xa0000000000001,
                0x6ec6bf9fb6cfb847fdaa9de1b41da011bdd0e11808debe43,
                0xf5f7c95d4080580011320a0c005af49d3f53d67564d80008,
                0x544060027ce1ca95c93a55a44105000c6e0781075af098a6]))
              (.leaf 5621 (packHex 0 [
                0x24000000000000030991bb3ef40,
                0xe24a6455640f98061a70c1800290d6b6877c392f0e8000a,
                0x6840c00470bd54d895b751d8408b000c45cdd9b7c1633980]))))
          (.node
            (.node
              (.leaf 5622 (packHex 0 [
                0xa000000000002b7f270bd96f0e72d2,
                0x66b58a627831602993610100000000000000006ffc8fc78b,
                0x9a11bc47b140848021fc8c0c007b60d8a7e502a9b8d8000d,
                0xe44060010fa560cfa1e832ebc105000308790ea2853c7d66]))
              (.leaf 5623 (packHex 0 [
                0x140000,
                0x13b36ff8aebb362f05b594869c6989430a37562020,
                0x4bd2885205a9bce2a3779816f0074b9181,
                0x80382e83eaff3f55624800029a880800148a3c681738b297,
                0x88206000f674499221a5fb08808500102ffbeb9cc2e3c66a])))
            (.node
              (.leaf 5624 (packHex 0 [
                0x24000000000017378ce9d055,
                0x80d06d2608585c5486cd061aec204000000000000015c280,
                0x48b0ae85295f06d5385204fe024c50387000000000000000,
                0x2e56b718e2d08b6f863c901d4006eba30607f526e0a67b72,
                0x56a6b600ac0014d6285001a76e2f98bbf241c700001f6102,
                0x800c71c09669b6b655fb00002f061400246a149f50ca6f64,
                0x8820a0008928130b1128d2f04089001489beb28d2e9b4b16]))
              (.leaf 5625 0))))
        (.node
          (.node
            (.node
              (.leaf 5626 (packHex 0 [
                0x100000000000000,
                0x361713ba63d0f7f744367be14813f80931a8e180d209b308,
                0xb711b1c282802b0005358a1400031c46637480e57af80001,
                0x7830a0028a2386e94c380104c0890002449341396f1f372a]))
              (.leaf 5627 (packHex 0 [
                0xa00000000000924c8ed8c61008cf5c,
                0x4050d6e34c4a2051c49901000000000000000881cbf67ddd,
                0xdc3968c1eac0b7803a620c0c011a5632123c1badaac80014,
                0xd4404001a15781da61a6adc5c1050004266c37090a44989e])))
            (.node
              (.leaf 5628 (packHex 0 [
                0xa000000000001c6cf08cc2f05c1c37,
                0xf98c01e2783168299af90100000000000000007cc136ac7c,
                0xee1461dbaec0848022010c0c008cce52eb9b0303bac8000d,
                0xe4406005d2c2242c1409b7cbc10500076a809602ca233c62]))
              (.leaf 5629 (packHex 0 [
                0xc0,
                0x11a73a8c23a3ef513f400053620b004645bb4e3f908db878]))))
          (.node
            (.node
              (.leaf 5630 (packHex 0 [
                0xa0000000000001,
                0xf8344eb24bbb7a8c62710a61b41da811c330e11cb67e2887,
                0xb558bb426a00580011360a0c002d16817ec1f11e13880008,
                0x54406002676f9fe77b7d1782c10500033019a8417b7aa65e]))
              (.leaf 5631 (packHex 0 [
                0x60000000000ed773f6,
                0xee125df4b1d0ecd97bf270401865da9c80a0000000000000,
                0xc92e34f8e2653eddd5458ba18018b00d1c08e124262503b0,
                0x7303b1d260804c000d7f8a0c05f666125dfe3c0cf5280006,
                0xf04060026e8e147f4b95e2b4c1060098838d09859fbb953a])))
            (.node
              (.leaf 5632 (packHex 0 [
                0x10000000000076f9f4a751445,
                0x3d0e819cb40a8f9176a1e2e304020006cfc84f7ce279b4b8]))
              (.leaf 5633 0x4d279619cbe72552a))))))

/-- Kernel-checked Algorithm 1 certificate for `5570 ≤ b ≤ 5633`. -/
theorem certChunk_087_ok : ∃ node : CertNode, verifyNode node 5570 5633 = true :=
  ⟨certChunk_087, by decide⟩

private def certChunk_088 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 5634 (packHex 0 [
                0x30000000000043123f9452d52de1e3538,
                0xfa271b827682d49dc8040af46f8d74e4ac9cced001b8003e,
                0xe85020007d10da2a03edd14dc1030004cfb6848e0f7847ba]))
              (.leaf 5635 (packHex 0 [
                0xc00000000000860,
                0xf1db030cadb98152a3900e32445784960d90140000000000,
                0x15b8a560b1ca7a9b463f8bc0ed0059920c10a298b5881,
                0xdf88276e6480328006d50a0c003677e1d604e4b050b00004,
                0x28306004e5f860278f8a7ca0010600047f286aaadd0d8f78])))
            (.node
              (.leaf 5636 0x100025288f95f757198a4)
              (.leaf 5637 (packHex 0 [
                0x600000,
                0x97546bbee2ab2c6d31e3023b1581be8197c708060,
                0x7501ce111c46f745680001bc18600047d38afc942be4146]))))
          (.node
            (.node
              (.leaf 5638 0x704140e170c848de02)
              (.leaf 5639 0x5e17bd0ff7104e804))
            (.node
              (.leaf 5640 (packHex 0 [
                0x180000000000,
                0x1e1c146e04c952f7dca47837447055704145f1c28000000,
                0x5be62f066a7d785e210d2813c005b31182002483,
                0x528ca2a5a78eef0003fb080c016c0e7f1f32f2ddc1980002,
                0xc8306001301a62a4da5acf32c10600020f13d2d19d463186]))
              (.leaf 5641 0x58d2b03d98efb50ee))))
        (.node
          (.node
            (.node
              (.leaf 5642 (packHex 0 [
                0x800000000000243488b66a4d1d2aed,
                0x3f236e627831b029f9c100c000000000000001b15b3a2249,
                0xa50d873ae4c0550010458a080035998978d42352c6900003,
                0x24304000b349ad0443b606f7c084000d6c12e1255c6f063e]))
              (.leaf 5643 (packHex 0 [
                0x200000,
                0x336b029dfc95b8c684b727d0f211280b56507020,
                0x125fbc5e3e6db5f05c00012818200206be2f68b5fd86202])))
            (.node
              (.leaf 5644 (packHex 0 [
                0x10000000000000244bb2f5f76,
                0xb1992805abd861064003575c38200062131743a6e13c93e]))
              (.leaf 5645 (packHex 0 [
                0x600000,
                0x2649334008e756965b3420770de0f20092f947060,
                0x20b2aacd7bde0cdeb400010a1870004e3d3ef328de87b4a]))))
          (.node
            (.node
              (.leaf 5646 0x3537cc3674b93864a)
              (.leaf 5647 0x288cbce57765e3632))
            (.node
              (.leaf 5648 (packHex 0 [
                0x200000,
                0xbf6a82f1dd6a57a064a9bca551da2bb835d6e88020,
                0x313fee239ee382eb5000028618200061fc7871f7b2b776e]))
              (.leaf 5649 (packHex 0 [
                0x8000000000000654bcfbbd08,
                0x25b5ee41106487b08b605cfae38100026db262106d7ed9a2]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 5650 (packHex 0 [
                0xe0000000000327f,
                0x2ef70e7350a876f729d3d23cc5a5871b0710180000000000,
                0xbef89b4d47905309dfedd3c2e02e50178871c28000000,
                0xfa3ef83cc64793bacbf380be0026f8142002bda,
                0xdd3811d7652405000204081003407ae744018f1d9cb00001,
                0xa8308004972270a5b508302740870005cb90e7755bb97af8]))
              (.leaf 5651 0x275ad1d9c8eb36fc0))
            (.node
              (.leaf 5652 (packHex 0 [
                0x153626,
                0x7cdc05dfb65fe7a01060029fe281000231cfe0e88e6957de]))
              (.leaf 5653 0x10002ff12788ceca7d0d0)))
          (.node
            (.node
              (.leaf 5654 (packHex 0 [
                0x4000000000000001803203f5394da2c0c724605ac01cb,
                0xb86020006aaf68825c3ae4074102003552c65da178bdaa56]))
              (.leaf 5655 (packHex 0 [
                0xe0000000000219f25cec94989191e0ca8fab632846004a5,
                0xc8101800000000000005f7496b51dca9213dee96f4270253,
                0x105ac1c2a5caba331ddad8702e16009e001cc61420020c1,
                0x8e3d6eb618bf7b00019508100006c63877d664723e480001,
                0x64308000c9a75a225b356291c087000205b561260250b0fa])))
            (.node
              (.leaf 5656 (packHex 0 [
                0x1270c5,
                0xf39831fb74d47ba015800422228100043428a270fb9f8e7c]))
              (.leaf 5657 0x5c0f4a2df45eecc44))))
        (.node
          (.node
            (.node
              (.leaf 5658 (packHex 0 [
                0x200000,
                0x1c9a694d077872993f08163f106131c0d90247020,
                0x16aa097bd509418df8000144182000744ffe0f988b72694]))
              (.leaf 5659 0x1f5a7d1d98e7a52f3a))
            (.node
              (.leaf 5660 (packHex 0 [
                0x20000000000000013bf2d5,
                0x179993431d0468b01e000736c30200034f103f87cd12ee7e]))
              (.leaf 5661 (packHex 0 [
                0x30000000000000060edae4,
                0x3e3d5f3d513c0c903be016bc0303000387ca4b311274807e]))))
          (.node
            (.node
              (.leaf 5662 (packHex 0 [
                0x80000000000003d52c044980,
                0x16e0f0e39d1386c074e0454fa3810005c4220d43895090fe]))
              (.leaf 5663 (packHex 0 [
                0x80000000000004,
                0xa1536c6c13bcf2b3471e12e21426e01be590e0cadc53b7ba,
                0x7f9bfbd46c8046800bf98a0800679e38cfe1db6fb5200002,
                0x903040060883f020ff333133808400059e1df7e057a956f4])))
            (.node
              (.leaf 5664 (packHex 0 [
                0xc000000000000057390a2a88c4,
                0x1a003cf18c11a0077618c080043ff245c29d6ba8f18000b,
                0xe8404000ab21d81d49c212e3c0830005688602dbe3149be6]))
              (.leaf 5665 0x2a1435a4ee5222476))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 5666 (packHex 0 [
                0x60000000000001ec3b38a73795728,
                0xda89c0fe1cc1fa813d228e08005c9a7b1c9bfcda08b80016,
                0xd44020009e3730af82a09427c08300023be2825c3849c5dc]))
              (.leaf 5667 (packHex 0 [
                0x100000000000000b4d8a68,
                0x7e9c8a637a6dc07046401dbb830100035db86247b35b69fa])))
            (.node
              (.leaf 5668 (packHex 0 [
                0x1000000000000303c5b0d6513,
                0x7cbc7d92b30b88d0a8807fa6838200085f3605752671d2ec]))
              (.leaf 5669 0x10003b82eb5042bc235b8)))
          (.node
            (.node
              (.leaf 5670 (packHex 0 [
                0x40000000000000010276eb32ba777f73656ca05b801d2,
                0x38602002bb5778b407267c3401020003dde488375d62ce9c]))
              (.leaf 5671 0x45b0c2c5b46dc7862))
            (.node
              (.leaf 5672 (packHex 0 [
                0x400000,
                0x2dcd0d411d70778ed337912731501aec1800188040,
                0x1293d9662de4f1f94c0001ae1840005924e0c637c1329a2]))
              (.leaf 5673 (packHex 0 [
                0x200000,
                0x56e3ae10fd734ea5638f91fd17c202c204f608020,
                0x5784f27ff0e35680a40001f418200051a53c072491c67b6])))))
        (.node
          (.node
            (.node
              (.leaf 5674 0x2bc99d24d32591a2e)
              (.leaf 5675 (packHex 0 [
                0x100000000000f7e21490115546a25c839a687648c74,
                0x90ade4a901c00000000000068d3d0ac41a2d719e0a16eec3,
                0xc844a02d5141c300000000000000202358645b58a579a119,
                0x558143005e7a18282b643949316a3e1d920005f000c4f142,
                0x1f54ac5b4ca4faacd20000cd08100990f254b8a9900fe1,
                0xf0208002a184e63ebcecc68280880003735b81376c918306])))
            (.node
              (.leaf 5676 (packHex 0 [
                0x400000,
                0x4340c1f637cb8f04beab1fd0b00b08056f447040,
                0xc723d9b55aec2042ec0000cc18400023985353a3c2838d8]))
              (.leaf 5677 (packHex 0 [
                0x1000000000000009ce9bb4,
                0xc95e346ca045533042801b1ce30100033b4b2fb85551527a]))))
          (.node
            (.node
              (.leaf 5678 (packHex 0 [
                0x20,
                0x272d10d176b0bf40668000eaa201000437f11d92967722c2]))
              (.leaf 5679 0x6ada0032f864f6d50))
            (.node
              (.leaf 5680 (packHex 0 [
                0x600000000000004a026855e9d4e5c,
                0xeebe58d621026a01b97d8e08086c6840b946d5dd8028001c,
                0x7440200126dc2343b73f6e3e410300025dda67065dd5df4a]))
              (.leaf 5681 (packHex 0 [
                0x80000000000000f2b6dbf69f,
                0x56559731c85485f060e032bb2381000848caa61b6819b06a]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 5682 (packHex 0 [
                0x1000000000000000ad140e,
                0x678c92567f437e3023800988030100059b1c20b7b42d7b44]))
              (.leaf 5683 (packHex 0 [
                0x200000,
                0x7648669c2d6d4c80ca842b0e00f640974e07020,
                0xd657b7f153803a1b400010e182000300c9a099008565ea])))
            (.node
              (.leaf 5684 (packHex 0 [
                0x5000000000080adbcf,
                0x2966a5ab8ecc0ad78b272408066f2188080000000000000,
                0x2c637493d7f6a7f69afc78613011d807a2d0e0c14639fcb4,
                0x4aa944ed4c00278004880a0800500c260a4e16d4ec200001,
                0x58304000c06734afe8d2a64c40850014e3e48e0a3d08f6fa]))
              (.leaf 5685 (packHex 0 [
                0xc000000000000000a030d192c9334c2e998a604100106,
                0xd4608000c08b377ed737286ec1080006200143372dbfc066]))))
          (.node
            (.node
              (.leaf 5686 0x224372dda22addeb3e)
              (.leaf 5687 (packHex 0 [
                0x200000,
                0x2511259b8b07de6e77fc4dc9b16e1e501d40688020,
                0xe4ec47706e6db96340001dc1820002e9ae3c9e95f54784])))
            (.node
              (.leaf 5688 (packHex 0 [
                0x4000000000000006cb0d99e555b08ce501a2e076402c9,
                0xc0602000d8ed77629e68f36b81020003d996a998d2b8b052]))
              (.leaf 5689 0x16869b3f97c8fef02a))))
        (.node
          (.node
            (.node
              (.leaf 5690 (packHex 0 [
                0x480c11ea16a71805d1b98026c0070,
                0x1c5020002ca8e9a876195d1c4102000b874eaf8923c520d2]))
              (.leaf 5691 (packHex 0 [
                0x102d91,
                0xa8a5109342cc5600a80014202810006e6ad9de2d684ef5a])))
            (.node
              (.leaf 5692 0x27744841d3265192e)
              (.leaf 5693 0x2000313607017cc58efc2)))
          (.node
            (.node
              (.leaf 5694 (packHex 0 [
                0x40000000000000063b00d2d1694c0bad20dae06b0025c,
                0xdc60200145d374a400a714a4c1020002308b9885f44c76cc]))
              (.leaf 5695 (packHex 0 [
                0x10dc7d,
                0xbacbe9fdcfc134400d4001db228100021f86689548d7a224])))
            (.node
              (.leaf 5696 (packHex 0 [
                0x60000000000002123e9e8839bdd68,
                0x2d5c833a1901a300e7158e080058fb058d88473c1d900012,
                0x7c40200075b7f383ad65aab20083000378ff65efbc777a6a]))
              (.leaf 5697 (packHex 0 [
                0x200000,
                0x1283b482bfae489aca830fb0c00c7406a3987020,
                0x1d483e6b7d37f9cdcc0000e2182000a51f236a3f25afc5c])))))))

/-- Kernel-checked Algorithm 1 certificate for `5634 ≤ b ≤ 5697`. -/
theorem certChunk_088_ok : ∃ node : CertNode, verifyNode node 5634 5697 = true :=
  ⟨certChunk_088, by decide⟩

private def certChunk_089 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 5698 (packHex 0 [
                0x20,
                0x23da67536c308f3280003ba2010003dbb6e82005adf96c]))
              (.leaf 5699 (packHex 0 [
                0x200000,
                0xad2ff84b1ea7169ecf0f0d4716c1e281d00b48020,
                0x6dbf375a00ed8eaac0001da18200024cbb06859af15056])))
            (.node
              (.leaf 5700 (packHex 0 [
                0x2000000000000df5d315fcf9aaaf2d68d56d845,
                0xc07a407691920380000000000001561e912173382938613e,
                0x5e85104e00235863860000000000000001331dd4d95ee0ae,
                0x73956f018e00544a28500f01a359272c824622a000648102,
                0x9dbb77c658c808e00007786100020df276eeb34a9f4,
                0x68208000063ee2589a4ed126c0880005275af9d0a2fc12b2]))
              (.leaf 5701 0x10002d1a504e8e75b9516)))
          (.node
            (.node
              (.leaf 5702 (packHex 0 [
                0x10000000000000001960e2,
                0x73a6d637bbc7b4902b800d6203010008f12664cee3b79f76]))
              (.leaf 5703 (packHex 0 [
                0x20,
                0x137ab594bdd8dbe0574000cc820100025a28ea007469c718])))
            (.node
              (.leaf 5704 (packHex 0 [
                0x4e490f7f53116fca0a9f802b80086,
                0xe850200071cbae801d9e9d91c102000594925e687ffa45de]))
              (.leaf 5705 (packHex 0 [
                0x20,
                0xde6996611b743e0b40005c820100057eb737e269869b78])))))
        (.node
          (.node
            (.node
              (.leaf 5706 0x2492a1e362a1db600)
              (.leaf 5707 0x303fd496cbc05ae78))
            (.node
              (.leaf 5708 (packHex 0 [
                0x1000000000003d2fd360cf1df,
                0xc22c3adb9e338e815261978fc4020005f5c6610a23f7bf10]))
              (.leaf 5709 (packHex 0 [
                0x4000000000000000a3044d3a624d2005d7ef204a00147,
                0x8602000c2fb7bb482d454744102000c296e8bfff192394a]))))
          (.node
            (.node
              (.leaf 5710 0x29c88ac64de113798)
              (.leaf 5711 (packHex 0 [
                0x6000000000000010b1d2b7fe38629,
                0x270e499a1381278081468e080056a7f2b13c4caa5d80000c,
                0x8c4040004adc94912d8f4caa408300038ee7c0e555449f96])))
            (.node
              (.leaf 5712 (packHex 0 [
                0xa0000000000006,
                0x62e4febb91c059278b3207224c2cb8234058e129056db8fb,
                0x11e4ef695f007a801dc48c0c010d72a2ba10438e6a98000c,
                0x9040604d36ae6971547aab74010500025075f47f0fdc2c76]))
              (.leaf 5713 (packHex 0 [
                0x40,
                0x7677aa71e940211ffc0008ba2030003278db778ff9b56ce]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 5714 (packHex 0 [
                0x800000000000bebc2099cb4e,
                0x1aae03aa24fc8cb119212b4da401000595a4dbc58e633dfa]))
              (.leaf 5715 (packHex 0 [
                0x8000000000000b,
                0x62a0ac1e407f401300e6ac62542db82491f8e0cb8a2d34a3,
                0x377bd8acfc0050000eaa8a08005b75804d82257050f00002,
                0xf030400236c84c0726ce597840840002482987b49d43a7dc])))
            (.node
              (.leaf 5716 (packHex 0 [
                0x213237,
                0x90f6caec4f9ecfe00e20021002830010131235ddc59dc2aa]))
              (.leaf 5717 0x3000405d8245d756ac444)))
          (.node
            (.node
              (.leaf 5718 (packHex 0 [
                0x200000,
                0x2d8a2ce179c031f230ae0328115c1c681a41bc8020,
                0xfa87a93c1cb0afb600001c21820003738caa1e6a01a17e]))
              (.leaf 5719 (packHex 0 [
                0x11717a,
                0x9cfb79060f159a01a2005bda3010003dfd7322e94d9fd36])))
            (.node
              (.leaf 5720 (packHex 0 [
                0x80000000000001,
                0xd97b24932921622071af05e16c16d00b7900e0c18e6ffa1c,
                0xcdf51de053802f8006258a08003805cdd845292a90880001,
                0xa4304002c2ba70a95bdec73580840031ea1fc46a72f2048c]))
              (.leaf 5721 0xc73d2ab1df79848d6))))
        (.node
          (.node
            (.node
              (.leaf 5722 (packHex 0 [
                0x400000,
                0x1fc4139e65fed6d65a9038b0c60ce40708007040,
                0x40a3d295d618c3a4b80000e8184000264368563ff2c5810]))
              (.leaf 5723 (packHex 0 [
                0x12d057,
                0x7fcc23b15d836200114002e402810003c251185ac0eb1ad8])))
            (.node
              (.leaf 5724 (packHex 0 [
                0x6000000000009c6417a03f1520e19a8f9,
                0x2be71ce2a1c3298288081cb758b78926acca3fe001cc0043,
                0xa8506005fbf0bdbd0fe355a741060028362ba5696d89ebfa]))
              (.leaf 5725 (packHex 0 [
                0x900000000002b189fbd6acba47aed63fc,
                0xabd9240394054649880cc8fc83314a34eb3f28c40234005f,
                0x2c50a004ad6fdd0a646f2cff41090009dc177852eb668dfe]))))
          (.node
            (.node
              (.leaf 5726 (packHex 0 [
                0x20,
                0x1cd839220eb575e8ec8000882201000279d554df1323f92c]))
              (.leaf 5727 (packHex 0 [
                0xc000000000000025632844669c,
                0x28f38bc4fc0d30049a90c0800e8fa72b0a0f51e37180008,
                0x9c404002e85e9be0fb1d44ddc0830003b235c9f8673f7efa])))
            (.node
              (.leaf 5728 0x100025842e28d0970147c)
              (.leaf 5729 0x10002376e01fa8a89b734))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 5730 (packHex 0 [
                0x20,
                0x28251705cf815e609c000494201000b7f5e06d3728eef22]))
              (.leaf 5731 (packHex 0 [
                0x1026d6,
                0x932059f0c1d55d600b40016c028100425d1cd986e0c6ef24])))
            (.node
              (.leaf 5732 (packHex 0 [
                0x10000000000019e8f9a0691e6,
                0xa49982d2894c8ca11681269e2402001eb545186de917a63a]))
              (.leaf 5733 (packHex 0 [
                0x60,
                0x1bc98193f9597c42ffc000d122050002940e343c845cd446]))))
          (.node
            (.node
              (.leaf 5734 (packHex 0 [
                0x8000000000079847aa09f1e1aed1df,
                0x5027bb23ec5ed87b57e900c000000000000000eed4aadf56,
                0xbe4294fb63408a80247f0c0800d8d4d6ed597094d5980005,
                0x6430400035b1c82a3a6466650084000a72b7538c83c9ae96]))
              (.leaf 5735 (packHex 0 [
                0x200000,
                0xaa083c98883e51b23fd3eb0ac0a9805127c7020,
                0x9d9f062ace0f2a3a380000c6182000ced50890aa28142e6])))
            (.node
              (.leaf 5736 (packHex 0 [
                0x20,
                0x2c31cca39b7372bff40006862010003951a330f3f8eb11c]))
              (.leaf 5737 0x2947f554a9a79b856))))
        (.node
          (.node
            (.node
              (.leaf 5738 (packHex 0 [
                0x1c0000000000016fa2cad4e1365c31c8b53b0c5,
                0x18676059a822030000000000000049faf252017bf4411b76,
                0xd181cb00a984182928436178b63f94c0123007f001408142,
                0x15670664407c1c5bc700012e88100020c65952a2d73f69,
                0x782080010906c9b277af177b0087000457af0ffbe48f8de2]))
              (.leaf 5739 (packHex 0 [
                0x1000000000000000d6e321,
                0xe71139222420dc7030c0102d83010002b84018a39c7729d6])))
            (.node
              (.leaf 5740 (packHex 0 [
                0x40,
                0x215a43be212b9ea3cac000ea42030002dd359a50c50835e6]))
              (.leaf 5741 (packHex 0 [
                0x3000000000000058c5f9faaf2,
                0x6d1e879ad9ec863066c037fa438700087aa31b5092aca114]))))
          (.node
            (.node
              (.leaf 5742 (packHex 0 [
                0x80000000000016c9aa4d0fba1cb08e,
                0xe17aaa62c039803589c900c00000000000000090d6b4938a,
                0x7ec1826a72c05f0013840a08007185eb5ea5ee2433400003,
                0x8c3040000ff499d10b9ddb1040840002cdb2191e46546d9c]))
              (.leaf 5743 (packHex 0 [
                0x3000000000002db16eac1e242711371d8,
                0x36b1b226a42bd1608041feffca1b5288ede199801b0003d,
                0x7850200168b089abd3a3ede681030003a1550b3bbeeac9b8])))
            (.node
              (.leaf 5744 (packHex 0 [
                0xc0000000000000618edbf04081,
                0xbab7ce45bec11a0077a00c080061365d5b467c1e17f8000b,
                0xe8404006f681d99f3e03d6ba40830003d1cff517af2c4aaa]))
              (.leaf 5745 (packHex 0 [
                0x800000000000040f8c438176,
                0xbd2d3037e4fa877084e055e10381001078d777f8fb16871a]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 5746 (packHex 0 [
                0x103d0f,
                0x2a9aea35bb561bc00a00012a0281000adac102b2ae84d45a]))
              (.leaf 5747 (packHex 0 [
                0x20,
                0x73768b4e05005c63e4000ce420100059d8488388e96e1de])))
            (.node
              (.leaf 5748 (packHex 0 [
                0x1a7705,
                0x79b696e0da6b192012e00357e2810002c2a1f79110a46476]))
              (.leaf 5749 0xb7cf123597fd84c2e)))
          (.node
            (.node
              (.leaf 5750 (packHex 0 [
                0x20,
                0x174f8158d2eb3def28000564201000313bee305762555dc]))
              (.leaf 5751 0x2788df89f89c5c5ae))
            (.node
              (.leaf 5752 (packHex 0 [
                0x10499a,
                0xef856268984f90400d2001d4628100036dbf57833597f97c]))
              (.leaf 5753 (packHex 0 [
                0x16f3cc,
                0x20807dffa17b4f201ba0064c630100031825455a5f576280])))))
        (.node
          (.node
            (.node
              (.leaf 5754 (packHex 0 [
                0x20,
                0x8e2e1a4b2650d0dcfc0008662010003d8adbd71979ef264]))
              (.leaf 5755 0x214ac1894b781c702))
            (.node
              (.leaf 5756 0x10007c39f20e2cb318cc8)
              (.leaf 5757 (packHex 0 [
                0xe00000000012da2,
                0x70c80eac9907e692763ae651c88a8e2ab012180000000000,
                0xe45598607df431ca79ac637c3b042002a7ef1c28000000,
                0x212ca4a1199abf29d014580ff003fbc182005732,
                0x2a835942e4be750002fc880c007c2077c28e77e6daa80002,
                0x3c306001d3a3a0dabcb0017b80870043ebbd3fdb2c2c9326]))))
          (.node
            (.node
              (.leaf 5758 0x8009f608d35a63ba6)
              (.leaf 5759 (packHex 0 [
                0x20,
                0x24832db849217cc92e8000c942010002fdb822ad7fdb2852])))
            (.node
              (.leaf 5760 (packHex 0 [
                0xc000000000001085e396a5b5785ef,
                0x5f96c5be22428981df9d8e1006638bfde191a339d4c8001e,
                0xc4060008e2aa9bcb13e807e81060008bec540a394b50964]))
              (.leaf 5761 0x26c0d6a293e8c967a))))))

/-- Kernel-checked Algorithm 1 certificate for `5698 ≤ b ≤ 5761`. -/
theorem certChunk_089_ok : ∃ node : CertNode, verifyNode node 5698 5761 = true :=
  ⟨certChunk_089, by decide⟩

private def certChunk_090 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 5762 (packHex 0 [
                0x1000000000000001de26e3,
                0xdec7724bcc80c7303680137b230100030317417a2cc41d3e]))
              (.leaf 5763 (packHex 0 [
                0x200000,
                0x18de2f859ee30efb243439490f211000b2a3c7020,
                0x27f3b5e16b7857fe54000124182016ef147198a0402231c])))
            (.node
              (.leaf 5764 0x331cb36116cf22a76)
              (.leaf 5765 0x40020fcbe64bfab3ff54c)))
          (.node
            (.node
              (.leaf 5766 (packHex 0 [
                0x1000000000000000bb60a0,
                0x41b342bfb79371b028400bc42301000ae49e6869bd4d3f0c]))
              (.leaf 5767 (packHex 0 [
                0x200000,
                0x7c5674ecf0dc0f31b375d9d0c40cd006f6e47020,
                0x1d15e8d5b58010102c0000e8182000330ca29a528244a7c])))
            (.node
              (.leaf 5768 (packHex 0 [
                0x600000000002064857,
                0x981833bf4658e2f24391f22ea83c057080a0000000000000,
                0x2d0919bd35abd134c095c4e13c12f0086e70e103764095ea,
                0x6873413f38803d8009798a0c014ac8c625200db69ff00005,
                0x50306005e51164d6fb10ce45c106000249e2ca8933cb328e]))
              (.leaf 5769 0x3c9ed1ba30599e484))))
        (.node
          (.node
            (.node
              (.leaf 5770 0x10003a8a2b788b283d036)
              (.leaf 5771 (packHex 0 [
                0x100000000000000045add4,
                0x62667f25da92a5f021000876430100026b702d30e308baa0])))
            (.node
              (.leaf 5772 (packHex 0 [
                0x14000000000001c5ff4c11dc653088b,
                0x88504d220825f01ac7d0e200000000000000010f2e18f8d1,
                0x4a6733116fc06b0017e20c180197b77021801baad938000a,
                0xa440c0065bd850fbdef4bcb4c10b00023b66a101476ccab0]))
              (.leaf 5773 0x1000789849adf7c2ee06a)))
          (.node
            (.node
              (.leaf 5774 (packHex 0 [
                0x140000,
                0x3d0427a844f44bfb08338cfd9c6b097c0aa15e2020,
                0x8b003ddb88ad94178fd2d8176007864181,
                0x8024e09b946e738268390002a9880c005037aa5ea4d86ee9,
                0x4820400031012feb8c28a7884085000aead44a836e9e335a]))
              (.leaf 5775 (packHex 0 [
                0x24000000000013e1a148184c,
                0x932e08c1e03d045586f206531e2040000000000000157680,
                0x93caedbdb7f8da10a8530516025ec8387000000000000000,
                0x2e24ecf381e72a0c4b90b01dc0071b23060974a594aa3a5e,
                0xda8f8e00ae00154e285001661a5fd8d699aad980001fe102,
                0x80066729d9ee98a9868100002f8614003942630523ac9c66,
                0x5820a0003f1ab57a249e8ce3008900072df3f7f0902890b8])))
            (.node
              (.leaf 5776 0)
              (.leaf 5777 (packHex 0 [
                0x100000000000000,
                0x5cd2fcb865e73c03b32e60e14c1458097b88e1810dea83c8,
                0xeae5182b46802b8005538a1400247f86ab1c59f6a3c00001,
                0x7c30a0017abea71a93f8e8534089000241bea4b107bb7570]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 5778 (packHex 0 [
                0xa000000000006e604ba67ad62c6dbe,
                0x70fad263584be85514f901000000000000000bbcf3a040df,
                0xa64abdd8d4c0bb003c370c0c05ce782e651742fa3a400015,
                0x4c4060029aff7ecda02ded7801050008ae0022caaf7ca9c6]))
              (.leaf 5779 0x444c6037a2cd9bf6c))
            (.node
              (.leaf 5780 (packHex 0 [
                0x1400000000000026d675f14827a5cf3,
                0xbafab4e20825f01ace28e2000000000000000091b45c1fb2,
                0x9b1a922250c06b0017e68c18003840574b7d428c6898000a,
                0xa440c007e2676c1df15215afc10b0002500c4d68bc4bb866]))
              (.leaf 5781 (packHex 0 [
                0x1800000000001dc1c82c15d43,
                0x31528064b0ae8de13e8170a724030002b3635d4b1c2f445e]))))
          (.node
            (.node
              (.leaf 5782 0x8129d3007bfc2b5a0)
              (.leaf 5783 0x4bac72420851fcf34))
            (.node
              (.leaf 5784 (packHex 0 [
                0x60000000000201bd12,
                0x6f9da577bfd33664c0b1f22ebc3c28f080a0000000000000,
                0x36967c1bdd8da22129b15de13c12f8087270e1086c0c2235,
                0xa5b378fc16803d80097d0a0c004ad512b8d1f53858480005,
                0x543060014115aeb6b9b463c4c10600048c7b3e617a8db3fa]))
              (.leaf 5785 0x10003fe4c8a7e46817dc6))))
        (.node
          (.node
            (.node
              (.leaf 5786 (packHex 0 [
                0x800000000000452da7d13d00,
                0x63f7b5a2395d8a30ce80b2f5e4010002be1a23f28a532b22]))
              (.leaf 5787 (packHex 0 [
                0x20,
                0x22dd9f7e5bec50d7b4000e9a2010002fafd01d7c66ebdd2])))
            (.node
              (.leaf 5788 0x1000506f6e48d19d21460)
              (.leaf 5789 (packHex 0 [
                0x20,
                0x4f3bf7683ad771b898000b7420100022fc561f497b2e02c]))))
          (.node
            (.node
              (.leaf 5790 (packHex 0 [
                0x400000000000000e9da5324a22fa998a84cd6072402a0,
                0xdc6020021a15dc29ac5ae03341020002e6e720f20af03ff4]))
              (.leaf 5791 0x3602ae540e8955ad8))
            (.node
              (.leaf 5792 (packHex 0 [
                0xc000000000001589acb47b16cc91e,
                0xd875a00222428b01e1d58e100b198d53f5f9dd996870001e,
                0x24406001be4f8eb2ebe3e811410600025dbcdc30611fab06]))
              (.leaf 5793 0x453c9ab356303399d6))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 5794 0x42379d90d81f48044)
              (.leaf 5795 (packHex 0 [
                0x180000000000,
                0xa63b529e77fa7d7910c094243b042402abac1c28000000,
                0x1f7e772023d1c1c7057168100004004182004d2f,
                0xe7b057739eb2b70002ff081001ef523dd282c14734100002,
                0x3c306000f8cd61d0e129dfe6c08600032f592566225f89ee])))
            (.node
              (.leaf 5796 (packHex 0 [
                0x200000,
                0x22d7042916d6b7474acea770a80a5404dc487020,
                0x1948b28a05d11d12100000c01820003f8bfaeaf82657252]))
              (.leaf 5797 (packHex 0 [
                0x200000,
                0x1e1cde03019a96249ab4e1f0b00ae0054e4c7020,
                0x195fcdd0adb738368c0000ca1820028e117786f257776b6]))))
          (.node
            (.node
              (.leaf 5798 (packHex 0 [
                0x80000000000043e81f8c95cf087507,
                0x9ee06fe2cc3af837dd8100c000000000000000781a6323e1,
                0x5a97a6ccd6c0608014238a080039de07d135cfbbaa380003,
                0xa03040004426b9332fa316cdc0840079443808350ec69f62]))
              (.leaf 5799 (packHex 0 [
                0x400000000000000066a903cf4c6c126e2242e04280111,
                0x94602000d27b4e00019b4d11c10200029bbe3b641ff5adf6])))
            (.node
              (.leaf 5800 (packHex 0 [
                0x2193e9,
                0x15d00888294147600ee002420283000451c7396f5c5969a4]))
              (.leaf 5801 0x1b6042f2f4d3bb3e3a))))
        (.node
          (.node
            (.node
              (.leaf 5802 (packHex 0 [
                0x1000000000000005be3a5f,
                0x930a34f05a90ca3048001ef8c30100023de669b468e0b1f6]))
              (.leaf 5803 (packHex 0 [
                0x20,
                0x178a008bc59130e22f0000f7c2010004d6321c6616128a5e])))
            (.node
              (.leaf 5804 0x100021b3d5d6567502cbe)
              (.leaf 5805 (packHex 0 [
                0x6000000000000462bf12712600e51,
                0xb5f08e8622028301d7c50e0810ca2d9c55fa8a6d8d78001d,
                0xb840200015a57d2e0d89b831c1030002cc51dc418e96e56a]))))
          (.node
            (.node
              (.leaf 5806 0x331f2171821f1db78)
              (.leaf 5807 (packHex 0 [
                0x8000000000002fa16e945782,
                0xd47a49216d918990be009bc46381000368c0cb47bd7b81aa])))
            (.node
              (.leaf 5808 (packHex 0 [
                0xc0000000000000885e23b8d0c5,
                0x37ae4deaa6c11b8078bc0c08002742385de9ce35ef20000b,
                0xf8404004aa3a120bb325732f8083000a1c982ccc3cb8d54c]))
              (.leaf 5809 (packHex 0 [
                0x1020b6,
                0x8bf31fd7c932b9800a20013022810015136ce6df9da885ee]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 5810 (packHex 0 [
                0x8000000000025be994a757631e1f17,
                0xe21ebee39453386328b900c00000000000000099ea07f1be,
                0x98c51fac6d407d801ef80c0801240821c24165db33280004,
                0xd43040007d014c1c6649fa9bc0840002c20e0a0ab89250f0]))
              (.leaf 5811 (packHex 0 [
                0x20,
                0x40f7ad9631774d0fbec0010922010002891d6a15fef929e0])))
            (.node
              (.leaf 5812 0x658f975b56c5c1098)
              (.leaf 5813 (packHex 0 [
                0x2011f3,
                0xf999ef057f2a94800c6001a9a2830003a361ecf80cbeeda6]))))
          (.node
            (.node
              (.leaf 5814 (packHex 0 [
                0x1c000000000007dbda7bdae5a43e2c8ef8b5945,
                0x2068305ad8220300000000000000254822ba18ef33d7194c,
                0x9f81ce00ab62182868381e102f37ceee6010080001435142,
                0x3027d5be523ebdb5bd0001308810011fc0f67714dbd88b,
                0xf8208001853ee2dce4b707eb4087000221bc7e1a2a9acb82]))
              (.leaf 5815 0x2c13d3103e2788a74))
            (.node
              (.leaf 5816 (packHex 0 [
                0x20,
                0x4be00a696818ec53f400084e2010023cca1f23e4b7a5ec2]))
              (.leaf 5817 (packHex 0 [
                0x30000000000031696823e134a398bf067,
                0x55fd198235025bad48040900873bea9ced58ca1001980037,
                0x985020001539acd16ebe5af7010300267dc1d8bbac2ee00c])))))
        (.node
          (.node
            (.node
              (.leaf 5818 0x6df54b4f61df4e282)
              (.leaf 5819 (packHex 0 [
                0x10000000000000002bda1b,
                0x7fd4c952ed1ddc102280091e430100609c8e15d35218555e])))
            (.node
              (.leaf 5820 (packHex 0 [
                0x400000,
                0x1a9b68937b369e0275500b9b0fc12180c63487040,
                0x2584edb4396d441be80001341840536a49fc64ce27ae0c8]))
              (.leaf 5821 0x20003ca658246c1e53cbc)))
          (.node
            (.node
              (.leaf 5822 (packHex 0 [
                0x20,
                0x147d84bfb5efa4197c0003f42010003511b40b4e4b350f4]))
              (.leaf 5823 (packHex 0 [
                0x100000000000000365383f,
                0x412d3081226fb9703b001640830100146366fe9899993a1e])))
            (.node
              (.leaf 5824 (packHex 0 [
                0x2127ba,
                0xb1cf58ea252ad360108002a7c28300069ccf6d4289850216]))
              (.leaf 5825 0x100042b4943763134590a))))))

/-- Kernel-checked Algorithm 1 certificate for `5762 ≤ b ≤ 5825`. -/
theorem certChunk_090_ok : ∃ node : CertNode, verifyNode node 5762 5825 = true :=
  ⟨certChunk_090, by decide⟩

private def certChunk_091 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 5826 (packHex 0 [
                0x8000000000000051dbdbd823,
                0x4e5cb72f70e2855053c027c48381003a01af63b7f55f6a4a]))
              (.leaf 5827 (packHex 0 [
                0x8000000000015a,
                0x50e42ce56d60b138c47cfee31c4430472b0100ecea0a8639,
                0xa3eed22aa4806c0018250c0800e821eddfd6408663780004,
                0x183040018e1322a4a0fd6b7a408400069fb088eb4e3fd2f8])))
            (.node
              (.leaf 5828 (packHex 0 [
                0x10ed6c,
                0xe0c5b5a1c37166000b400166e28100037b9b2a814915c70a]))
              (.leaf 5829 (packHex 0 [
                0x300000000000000053136e,
                0x9ef7d8a5707579f022e00941e3040006a1216ab83968beac]))))
          (.node
            (.node
              (.leaf 5830 (packHex 0 [
                0x20,
                0xd5c2facff334887c70000c74201000234b9e858e64e22ba]))
              (.leaf 5831 (packHex 0 [
                0x1000000000000007ade38d,
                0xe6f695c8291dabb03860149903010005c78559f9b1fdbab2])))
            (.node
              (.leaf 5832 (packHex 0 [
                0x10a07c,
                0x59fba3d54fc921200ee00241828100127713566f7f157492]))
              (.leaf 5833 0x94ed32d097301ff96))))
        (.node
          (.node
            (.node
              (.leaf 5834 0x100024bd24b53b3cca7a4)
              (.leaf 5835 (packHex 0 [
                0x20,
                0x1c6251adc86fbfde4c000490201000242964bffcd220538])))
            (.node
              (.leaf 5836 0x4f0b749ceba387538)
              (.leaf 5837 (packHex 0 [
                0xc0000000000000489898980fd67c9,
                0xfd37f90613c12e8086558e1000efc94e280de2afcd98000c,
                0xd840800323d06ec8a26da30ac08700133a03bf9c1762c20c]))))
          (.node
            (.node
              (.leaf 5838 (packHex 0 [
                0x3000000000006cd6f49e6e50b692c56fd,
                0xcd791aa258829c2088041e632a993adb6ee92b4c01a8003b,
                0x785020006b00b752195ba595c1030011a051ec32040d22aa]))
              (.leaf 5839 0x6edfa2b02db23b286))
            (.node
              (.leaf 5840 (packHex 0 [
                0x59fbf13d6f0544add0ee003dc00f2,
                0x946020008b6ff9e3fc4904b441020005321a5785fcc83be2]))
              (.leaf 5841 (packHex 0 [
                0x100000000000000012d93d,
                0x7efb2a9003c69cd01ec0078903010002d22b111ea4676104]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 5842 (packHex 0 [
                0x119965,
                0xfbdcd159e49e43a00d8001eb228100020f444bf3a095565c]))
              (.leaf 5843 (packHex 0 [
                0x103799,
                0x8a4219627733f7e00be0018ea2810004ec8f72fcda2a3b42])))
            (.node
              (.leaf 5844 (packHex 0 [
                0x800000000004dd7c34ec865f,
                0xa593848701d7906191221d44e401000c1b8ab98ca45f8a68]))
              (.leaf 5845 (packHex 0 [
                0x200000,
                0xb902738dd55d53b1cef4df0a409e40487987020,
                0x1d73d3b8d39811f4ac0000ba182001e058cdee7c2753166]))))
          (.node
            (.node
              (.leaf 5846 0x23526b743b24bb930)
              (.leaf 5847 (packHex 0 [
                0x10000000000000005dc52b,
                0xda3401b6c76cc502d400e40c3010002c27e001534af3c02])))
            (.node
              (.leaf 5848 (packHex 0 [
                0xa00000000000035049bef4f4709887,
                0x9a36de21f8242018afe8e10000000000000000a187626da6,
                0xc7a2a5f582c06700165e0a0c02c340fdaa26f84d1e20000a,
                0x204060055d20c6a26312afe781050002af879a695455874e]))
              (.leaf 5849 0xd0678b1380c7ead4c))))
        (.node
          (.node
            (.node
              (.leaf 5850 (packHex 0 [
                0xa0000000000039bae922a808d2eb36,
                0x49b822a31c4440474579010000000000000004ab9b9e1b57,
                0x9a102a3acd40ab80343d0c0c007ac014d90a3c3076e80013,
                0x24406000f43aaf007e5c0a7a01050007897992bb46a4523e]))
              (.leaf 5851 0x509ef943a145e4dfa))
            (.node
              (.leaf 5852 (packHex 0 [
                0x2000000000002836ec56aa0,
                0xd4dcdaedb35df9c5d07c807a43f203800000000000018c5c,
                0xf273088b6f7aa48c0d85204f402449a386b882f8ccab929e,
                0xc8e414019200562828505d2c6156eaf21312f08000664102,
                0x8017f008db41e60b7542000079061000629102735a0b6abf,
                0xf020a00434f2833d5829fcae40880006d378b12b7aad5fce]))
              (.leaf 5853 (packHex 0 [
                0x80000000000000,
                0x8a19adcbb3912370d2a296618c19d80e2150e0c3004151e1,
                0xac80ef962e803400072e0a0801afaecaf4a5e372b5180001,
                0xd0304000dcf6d99e1d68d49fc0840006b25caa6e741aed6a]))))
          (.node
            (.node
              (.leaf 5854 0x27a6695d94ba75ba8)
              (.leaf 5855 (packHex 0 [
                0x200000,
                0x2799194b999ce5ea904aa20d319022882458b88020,
                0x18722b587c95a179b8000210182002e9eb0bde50512cf6c])))
            (.node
              (.leaf 5856 (packHex 0 [
                0x40,
                0x904e9305d34a8af048000db020300051ef535f5162b57b2]))
              (.leaf 5857 0x5c2302662507611ca))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 5858 (packHex 0 [
                0x400000,
                0x50c92f813e532cba3c583f90b40b5405ac707040,
                0x1b8f80be8b162a22380000d0184002cefcaf08f11d6328e]))
              (.leaf 5859 (packHex 0 [
                0x20,
                0x30d608a56e265cf1000033018100025fa0c589d2812f90])))
            (.node
              (.leaf 5860 0x100032b70e66e31ea3a7c)
              (.leaf 5861 0x10005b15481b116c850ae)))
          (.node
            (.node
              (.leaf 5862 (packHex 0 [
                0x200000,
                0xdb66559916303fa2b85aa1ea525e3dac5f85f88020,
                0x21d0a1b06647eb8b3800035a2020019d1775c511c2c1d9a]))
              (.leaf 5863 (packHex 0 [
                0x1011a8,
                0xf9a6a1a0b71337e00d0001cbc2810008b77b837695cb7e3e])))
            (.node
              (.leaf 5864 (packHex 0 [
                0x2000000000000004a8f38d,
                0xd8537a01f735031041201a25830200a635feca47cd3067aa]))
              (.leaf 5865 (packHex 0 [
                0xc00000000000179,
                0xf5efe7ec46d066db4a3be2a03638308dd90140000000000,
                0x98096cd71a01b07e6e30ec0c0803f6b8c100d4212654,
                0xd480bd3e6a802a80052d0a0c0089a08c92278a89e6b80003,
                0x60306004cbe10a5f1354e40641060005fe0b4286dab599c6])))))
        (.node
          (.node
            (.node
              (.leaf 5866 0x4846ba8e1ffc83e24)
              (.leaf 5867 0x2fc1b8777ba971404))
            (.node
              (.leaf 5868 (packHex 0 [
                0x2000000000000001bd1d52,
                0x9bc69d5a61ceac702de00e9cc302000a803396abb8db5412]))
              (.leaf 5869 0x1000257f275ab6056e5b4)))
          (.node
            (.node
              (.leaf 5870 (packHex 0 [
                0x200000,
                0x84a0bfefed6be007db6ed0b0be0c44067a947020,
                0x13113f50abed880d9c0000de182000446bdbff0fa3a27ca]))
              (.leaf 5871 (packHex 0 [
                0x4000000000000000ed89206b22336a82893aa04a00147,
                0xa460200159dce32c303791e481020002c79696b7c80b02b2])))
            (.node
              (.leaf 5872 0x733d49c8aacddb964)
              (.leaf 5873 0x561f3693b4ea58a7e)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 5874 (packHex 0 [
                0x20,
                0x3684050093630c7ad400079c201000269dc442b3fbb6364]))
              (.leaf 5875 (packHex 0 [
                0x200000,
                0x12334d87a5ccb5527d7ad66571561bc0193ea48020,
                0x3c1d0c5fe513cd7f40001b818200022e2a73a0c0c247c0])))
            (.node
              (.leaf 5876 (packHex 0 [
                0x600000000000017963dd42c04e87b,
                0x1219286e1e0219015d8d8e08047b085c7a2fb919e4200018,
                0x504020007efcf5baf142d5d2008300024b28959ed84ab40a]))
              (.leaf 5877 0x10004ba0c60dba5b638ea)))
          (.node
            (.node
              (.leaf 5878 (packHex 0 [
                0x8000000000008929c50153d3e46127,
                0x5bd04ca31c44a047e53100c00000000000000047cb8da77c,
                0x7dccbedc80406c8018520c080080665211685d28fab00004,
                0x1c3040018a05033b1604763700840006472ad513be53680a]))
              (.leaf 5879 0x9044d84899cc9ee88))
            (.node
              (.leaf 5880 (packHex 0 [
                0xa000000000004f9b2985f15c142308,
                0x2c69e2632445684946b9010000000000000005cf14027be1,
                0xc6da38772140ae0035670c0c0100158c410cba1218f00013,
                0x74406002e7279575ee536983c10500082c4aab10b81d0a90]))
              (.leaf 5881 0x49815662e603bab5e))))
        (.node
          (.node
            (.node
              (.leaf 5882 (packHex 0 [
                0x40,
                0x496a38bd35004c2380003642030002f98d7a457046e9b6]))
              (.leaf 5883 (packHex 0 [
                0x43c4cc76e3b36f9132a9c02380060,
                0x8502001865947851f6fe75b01020002a091664921037700])))
            (.node
              (.leaf 5884 0x3b4bb7d78ab78c52a)
              (.leaf 5885 (packHex 0 [
                0xc00000000000000612b9c18c6be5df255cdda06300212,
                0x34608001c4882638d90a1eb081070003f1914fc23f7114ea]))))
          (.node
            (.node
              (.leaf 5886 0x31294eb4197918de2)
              (.leaf 5887 (packHex 0 [
                0x100000000000000438a5ae,
                0x77ca0dec392342703d001779430100055dc7251b6e07e84a])))
            (.node
              (.leaf 5888 (packHex 0 [
                0xc0000000000091b,
                0x328e9c6a06fc13887d70fe33047004c1d190140000000000,
                0x168cc68fa43d9964fb59a6c0f1805c3b0c10675ecee63,
                0xf476451cab00330006fc0a0c00701aa1e89a7217c2f00004,
                0x38306001ccc6470641f658d3410600025c477daf9665e590]))
              (.leaf 5889 0x288363d3ef0e75dac))))))

/-- Kernel-checked Algorithm 1 certificate for `5826 ≤ b ≤ 5889`. -/
theorem certChunk_091_ok : ∃ node : CertNode, verifyNode node 5826 5889 = true :=
  ⟨certChunk_091, by decide⟩

end Papers.arxiv_2406_06191
