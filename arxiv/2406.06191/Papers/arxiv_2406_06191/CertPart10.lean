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
# Algorithm 1 Kernel-Checked Certificate Part 10 (`1666 ≤ b ≤ 1921`)

Kernel-verified (`by decide`, zero `native_decide`) Algorithm 1 range-search certificates for
`1666 ≤ b ≤ 1921`.
-/

@[expose] public section

namespace Papers.arxiv_2406_06191

private def certChunk_026 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 1666 (packHex 0 [
                0x140000000000,
                0x7267f4bc41bb1069f842753c3f848e0321562020000000,
                0xd0068cf3e73e203289c380d5002f2f1818060ed,
                0x6b17ade7617349000163880c002fa9d71e3f06df60780000,
                0xa43060075fb205dfe962c9800085000258826d9937e53076]))
              (.leaf 1667 (packHex 0 [
                0x1005e7,
                0x995e9c529a494d20068000942281000278824bab486652d8])))
            (.node
              (.leaf 1668 (packHex 0 [
                0x200000,
                0x182a279b042cf7aefa1f223084074c02b9f07020,
                0x9b45a90255f395f540000a0182003400c1d917ef0b53a8]))
              (.leaf 1669 0x200020a3d1ee042c239a4)))
          (.node
            (.node
              (.leaf 1670 (packHex 0 [
                0x200000,
                0x6f7bbcecf8bf7c530e18c108a07c40307ec7020,
                0xe56fdcf91ac6fa9fc0000a81820004b89423998064679a]))
              (.leaf 1671 (packHex 0 [
                0x5a33efd71907fc03cec6c030800a2,
                0x24602000492cdbdc018284fec10200022565da4c20c692ba])))
            (.node
              (.leaf 1672 (packHex 0 [
                0x8000000000001f2d26e037527480f0,
                0x9f9d71e2a4367030e58120c0000000000000005937454106,
                0x87afcc043cc05e0013318c08002878fdf367873500180003,
                0xc44040000bf8714c0a66f68d40840004555c6764b25899ce]))
              (.leaf 1673 (packHex 0 [
                0x101f53,
                0xb6130a712534d1a00ac00150028100024f2a936b84348f1a])))))
        (.node
          (.node
            (.node
              (.leaf 1674 (packHex 0 [
                0x1009a7,
                0x7d256c254b9fcee009800110028100025e121d6a1c8111be]))
              (.leaf 1675 (packHex 0 [
                0x14574d,
                0x5362deb0652945a01d4006eb83010004f83af8cc3414fecc])))
            (.node
              (.leaf 1676 (packHex 0 [
                0x100000000000001373ef81825,
                0xf18e869c72bf85b05c802efe84020002e2e3262ad715f0ce]))
              (.leaf 1677 (packHex 0 [
                0x180000000000035,
                0x6e02b306b168ea60b3043722a8372031eb092267dbf70233,
                0xd89ffdc12b805f00137d8c1c010abffdc2bd7d761b600003,
                0xcc40e00024f1c6ec853e56cdc08d0002f1e1c803379d1384]))))
          (.node
            (.node
              (.leaf 1678 (packHex 0 [
                0x80000000000042d224732bcb,
                0x1adcb82e47c88a70d680bece648100034c6e932c846a9642]))
              (.leaf 1679 (packHex 0 [
                0x140000,
                0x2301f33764d8db645dc73eb430831f01ab062020,
                0xafdb986e5528b05d9168809d001c82181,
                0x800ce2ec94cc72144cb90000f3880c00260da3ba0d3e5abf,
                0x802060042b42c7ed7b955a7ac0850002bc42c24699e0468a])))
            (.node
              (.leaf 1680 (packHex 0 [
                0xb000000000175d2,
                0x24394695e0c6b4bba08d132563c505c0fcca140000000000,
                0x2266ef2d920b6ec8f140b170227c31f82a6211224000000,
                0x9ee39e53045aa5016e33adc2a0296013831204000,
                0x32b71d3b86cb2350f177182d0224008fba38,
                0x72653751a0b7f4010a65800e2002114306003cbaed6c1afb,
                0xefd388005e00079c286002979ed7fc41148e70a0000e0103,
                0xe993c8d70b6c888c100001986140005cc6ef5e939874f,
                0x820c000b3555126ce9b30e3808b0002c8185dcff4703180]))
              (.leaf 1681 0)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 1682 (packHex 0 [
                0xa000000000000bf422,
                0xcbf172b872b441d9fa713e19001535549100000000000000,
                0x17787f090a7c42404b28560b40890023f40e18009be5f9f,
                0xb4d2bb163880178001e78a1800aeaf367ee593d15d700000,
                0xcc30c0028b3be594c3caa9b4c08b000758293e0ea929364e]))
              (.leaf 1683 (packHex 0 [
                0x600000000004bc4766,
                0x3deb73e507b53b0f7a926c3f70642248a0a0000000000000,
                0xa3290b39099aaf91e6725da18419000d5da1011c3b89983e,
                0xf49e504d3d804e800e458c0c0032c9330f576951f2080007,
                0x9c40600b3b841921b3e942074106000a2fbdcea6ad58d06a])))
            (.node
              (.leaf 1684 0x100024f30ef05f5efa096)
              (.leaf 1685 (packHex 0 [
                0xc00000,
                0x280cbac3ddcdcdbb880fe60d71561ba0190ee890e0,
                0x1277cdee686047afe440001e620d0002cef31bb3544fd78e]))))
          (.node
            (.node
              (.leaf 1686 (packHex 0 [
                0x20,
                0x7a397cbe9be6adbbc0004ae20100025281e6aab299e1a2]))
              (.leaf 1687 (packHex 0 [
                0x11a16d,
                0x19171ce280f60d60116002e8030100106ad024dcb0c90b52])))
            (.node
              (.leaf 1688 (packHex 0 [
                0x512eea3bb01fce45b2c5802ac0083,
                0xcc6020000eba2c361de146b9810200250feb229238ac3d1e]))
              (.leaf 1689 0x12cff04475f934e162))))
        (.node
          (.node
            (.node
              (.leaf 1690 (packHex 0 [
                0x80000000000008,
                0x5faf646b847d314978197b62582de024c5e120db3cc0a8ea,
                0xff2a14d6580052800f7e0c0800608968c731b79f88e00003,
                0x404040010a9d24af9ba6ef13c084000942fcb850873703e6]))
              (.leaf 1691 (packHex 0 [
                0x20,
                0x1f902a55b1e1e5d988000498201000268a8c7bbbed4224e])))
            (.node
              (.leaf 1692 (packHex 0 [
                0x50000000000030a43e,
                0xe16c64662c2c548ef8b18e223823cd189080000000000000,
                0x49d8e4b306abdde12c66be0d80b00036a58e0c013109c95,
                0x3ce8792e51001c00029b0a08003dbbb4838e8c4854580000,
                0xfc304000a9f10fd854f62a9e8085000324123ee28365d986]))
              (.leaf 1693 0x30006fbffdcdf1902a2a0)))
          (.node
            (.node
              (.leaf 1694 (packHex 0 [
                0x5225e2e0aeb3719636494035400bd,
                0x20602000c36794813706960ac10200022706626dc6039612]))
              (.leaf 1695 (packHex 0 [
                0x30000000000000264ab6090d4c44fc97f,
                0xef930a209bc04698480401530df9f521809f65b400b4000e,
                0x3c5040013730c4d6746b73e0c10300037be477069ab6130c])))
            (.node
              (.leaf 1696 (packHex 0 [
                0x100000000000000046a07e761,
                0x3428edbcdf44832027600b5483820002d7e68542ed747fac]))
              (.leaf 1697 (packHex 0 [
                0x100000000000e705fcbba2650,
                0x458eac351b1a90e1a22243ff648200098aa9a3d26cbcf060])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 1698 (packHex 0 [
                0x200000,
                0x2ab24c7bbdf98b1ee8fe525a31a424f828b9549020,
                0x1c79d0af0ce7853a000026c20200045b1112c305df2cee]))
              (.leaf 1699 0x290c5d0b16fb39312))
            (.node
              (.leaf 1700 (packHex 0 [
                0xc00000000000001101bf3bc4096f0,
                0xcb2d91ee1000df8051360e1000a2846a70185715c0300009,
                0xd8408078b4485c5da3f36a9f80870009ff9b0249501f9110]))
              (.leaf 1701 (packHex 0 [
                0x3000000000000067af67108bb32991208,
                0x8e490f611880bc0e88040375012b8ae59a7b872c0108001b,
                0x58502000227dbfc8733a40bdc1030003d1cfc29ba74e151a]))))
          (.node
            (.node
              (.leaf 1702 (packHex 0 [
                0x1a88fe,
                0x7b95dc7a54bd29601960057663010005c7065cea3f3b0f12]))
              (.leaf 1703 (packHex 0 [
                0x3000000000034c09c5a866cdb9f08ef31,
                0x636d18621502239949041912a67cffc332e9208c01980037,
                0xc46020016697c9514156ca03410300022134bf0fa5f88406])))
            (.node
              (.leaf 1704 (packHex 0 [
                0x60000000000000045c906016ff920,
                0x4fdcf3060d00a78032278e08008d1f18dcd5294ad8b80007,
                0x20404005b1f68d069a352d4600830002012f100ac0675efc]))
              (.leaf 1705 (packHex 0 [
                0x6000000000000c24ea,
                0xa39dd9c0b9ee8375001188219422af4090a0000000000000,
                0xaa8aeb37d9ba51023650221080eb00585b8e101c7e9a889,
                0xb76f7285d380338007088c0c0083f6f3a4c3009929f80004,
                0x784060040a6958451927c1784106000203259f1db53c0716])))))
        (.node
          (.node
            (.node
              (.leaf 1706 (packHex 0 [
                0x10000000000000488aad3bc85,
                0xdb3f4fc8b85186c0748044f024020007fa3cb4c81f558d1a]))
              (.leaf 1707 (packHex 0 [
                0x3000000000000173794c45c0eec217db4,
                0x8e910ee10c00ae13080403641eb27121542c9f2001000019,
                0xf85020000e19ee8c6473b5614103001bb6f0c78ae27e7b9a])))
            (.node
              (.leaf 1708 (packHex 0 [
                0xa000000000032a3cfd,
                0x657ad0b788b3990c81323e390c53e74ca100000000000000,
                0x288eb4f0b0997b1e3e332fe120109806bfa0e1809c1c733b,
                0x27b3c0c5e580268004578a1401dbb0b56a54c0a0f6600001,
                0x6430a0007384a802a34632edc08a0004d94756d3c1225b96]))
              (.leaf 1709 0x300140b61eb18bf1e5768)))
          (.node
            (.node
              (.leaf 1710 (packHex 0 [
                0x800000000001be,
                0xd6e0bfa1b63bf7ea7c0b7ae3604c98565e8120f39dfcbb77,
                0xb912dd187c8079801d618c080004ecdcd942eeed97280004,
                0xfc4040013e328c1029f76afbc08400060ba18a5e32f41d76]))
              (.leaf 1711 (packHex 0 [
                0x10bf01,
                0x36361ee832e526200e20020ce3010045b11c94b8c5457136])))
            (.node
              (.leaf 1712 (packHex 0 [
                0x3000000000002a26f8dae43609cb69359,
                0xdb4917e206420a97890413a1b2301034ad0b689401900036,
                0xc502006025431e26fb09c7c810300044ac7aaefb6093ffa]))
              (.leaf 1713 (packHex 0 [
                0x11ce44,
                0x14f80ddcda42f06011c003014301000c9bbda405dc4e0502]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 1714 (packHex 0 [
                0x80000000000672c6571a9ff5aff440572,
                0x39f123e391853fd30a0c00000000000000352f8afefe95c8,
                0x2217a85e0cc0a40030620e1000127c958d3c3b5b0a680006,
                0xf440800bc4e2d8e4e696569480880003193c0b81072db832]))
              (.leaf 1715 (packHex 0 [
                0x400,
                0x3c408b2d0d28a140e78d203d000ed846020,
                0x67144442613f1f6b7400005c1820004dd253ae587da2810])))
            (.node
              (.leaf 1716 (packHex 0 [
                0x3000000000000ff10cee2389b945bde70,
                0xf0e91601cd01ae27c90413837d84eef138fb8a3c0174002f,
                0x7450200019aef58c6330f7430103000b6828fe13e8e97612]))
              (.leaf 1717 (packHex 0 [
                0x800000000000d322968212409a7b20,
                0x52b6fce35c4c3055a13120c00000000000000181d68a82f3,
                0xd2e39b93cec079001d300c08003f99b3f6809754fc200004,
                0xf840400274035257a93311b5808400053ddfa8e5765e216c]))))
          (.node
            (.node
              (.leaf 1718 (packHex 0 [
                0x200000,
                0x818992f3fb6b1272a3a11309608d003bb107020,
                0x145c5b6d99afc570f40000ba1820002d98a10183b13b0f6]))
              (.leaf 1719 (packHex 0 [
                0x15171c,
                0xdff576cdd83a45c017a004d7a301000476ce4916a9819804])))
            (.node
              (.leaf 1720 (packHex 0 [
                0x300000000000c9eb59d06ccb630077673,
                0xf20d1ce2a0c32784c90430707c986fc0ccb8794c01dc0048,
                0x386020002e95b1ae405ba787410300079123797be8f45b46]))
              (.leaf 1721 0x10002241ac031e3cfa048))))
        (.node
          (.node
            (.node
              (.leaf 1722 (packHex 0 [
                0x1200000000002774955127a2d59,
                0x74a8b294736348498050a24922000000000000014ff5a4cf,
                0x3f163264ce5cacc32834e01d580203800000000000001057,
                0xc0dc37dada5e9a185b830026000aada3860884daee4ec4ba,
                0x2f81f800da001f16305008aaf9c8123047df18a0002d4102,
                0x800f0955aaa6bd8b368f0000418614001f494a716c05dcb2,
                0x8820a003ab994ac0d3bc65be80890003e5a12f70ca1a98b4]))
              (.leaf 1723 0x2b35f6681872c9aa4))
            (.node
              (.leaf 1724 (packHex 0 [
                0x1000000000000013676afdcc8,
                0x570a142fed4d84d049401fd083820002ba5286664277fd8c]))
              (.leaf 1725 (packHex 0 [
                0x600000,
                0x36727b440b6a3ac9c15972b090085c036b947080,
                0x2abafe9e83ec7acf8c0000b21870003c46378fdf09111ca]))))
          (.node
            (.node
              (.leaf 1726 0x273a141b0ef308a10)
              (.leaf 1727 (packHex 0 [
                0x8000000000001fc7524b857caa0365,
                0xb44c85e23c2b282135b900c00000000000000243c4ca5952,
                0x8a07a8cca7c04f000e570c080107fea03250ee7bf7980003,
                0x18404000e9208ff771b34d0280840002405c9a3559b1be78])))
            (.node
              (.leaf 1728 (packHex 0 [
                0x6000000000014159414f0712da77a8961,
                0x39d320030a44051509088bbde7cc31cd1fc3b334020c0054,
                0xe06060019940308e03edd1ba8106000d0cf72a8126e11d08]))
              (.leaf 1729 (packHex 0 [
                0x11306b,
                0x23ed01d6e8d22ac01240032623010003ef9cdcc541c14aec])))))))

/-- Kernel-checked Algorithm 1 certificate for `1666 ≤ b ≤ 1729`. -/
theorem certChunk_026_ok : ∃ node : CertNode, verifyNode node 1666 1729 = true :=
  ⟨certChunk_026, by decide⟩

private def certChunk_027 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 1730 (packHex 0 [
                0x400000,
                0x142f6513dbb87d98b45ae64fa720c321c439b489040,
                0x9009c3e2775da4f48000031e20400021846a82b9026f270]))
              (.leaf 1731 (packHex 0 [
                0x3000000000001a81b6e7ad57a3c87334c,
                0xb79b16e1e601d5a149041365e0b4f88e6ac8fe4c01800032,
                0x4c50200128b5516cc098e3ba410300025030e7f041239216])))
            (.node
              (.leaf 1732 (packHex 0 [
                0x1000000000004ac2c863e78d0,
                0x525d1a6097eb8ea157a1a22bc482000634708ea654e8fe48]))
              (.leaf 1733 0x40004fce72c8727e6dccc)))
          (.node
            (.node
              (.leaf 1734 (packHex 0 [
                0x200000,
                0x6df904656831dda6d6418e10d40e380848c08020,
                0x2530f11e8dc2e1f4ec00011618200032fd8b50389854eba]))
              (.leaf 1735 (packHex 0 [
                0x5000000000000f5ca7,
                0x23ad04d13fd6b776c6d12c172412a8d89080000000000000,
                0x1952cc6d8b0fd8dc14d2ee0ac08100206b0e0c001a73ca0,
                0x3a1559f60280160001c28a0c0006a588c244ac9bf6e80000,
                0xc0306001231e738afd05216b4085000d459d4c4ebc5661e6])))
            (.node
              (.leaf 1736 (packHex 0 [
                0x10000000000001b3329130c5c8a,
                0xa8ef65f71e28432e02baa7921c00000000000004dcb6808,
                0x8a05d5f8e5299b424821b00ddcf1c375c16240d6a8804782,
                0x7a00b20023351828075673e39a06670d938003b000596142,
                0xa19702980fc69270b000071881400775ddf16107f069c,
                0xb020a003ac37b0469b0f1717c08800023d70460ce9a2c5a4]))
              (.leaf 1737 (packHex 0 [
                0x101b13,
                0x8a19bb5135a95000c4001a1c28100080359b88586f346a0])))))
        (.node
          (.node
            (.node
              (.leaf 1738 (packHex 0 [
                0x8000000000000004276a498a,
                0xaf69ee5a57bd834029c00c818381000b5ce10ce538edb73e]))
              (.leaf 1739 (packHex 0 [
                0x200000,
                0x20a11e1506bfb8e2d7d73b0640510017b247020,
                0xaf87ab89ebeb9b46000007618200166f99c509cc788ca2])))
            (.node
              (.leaf 1740 (packHex 0 [
                0x1000000000001bac89ed75c4dd26022,
                0xb34238e3004130420b1921800000000000000183634094d1,
                0xcb903f8770406b8018020c1000900da882c560d7d6480004,
                0x5c40800052f299b6356cdbf740880002cf61634177f1c70c]))
              (.leaf 1741 0x10002e885573360a6b862)))
          (.node
            (.node
              (.leaf 1742 (packHex 0 [
                0x600000000000000136f5fa32abe27,
                0x2015931a0d80b00036790e080046987aa79aeed0a4c00007,
                0x88404001c4984692c211d0274083000373640a28f44c51d2]))
              (.leaf 1743 (packHex 0 [
                0x800,
                0xe3e99be368dd621d24641513b1c0286c2f3d8c9,
                0xe0000000000000cc6eb6cda1dc0319f52cf9618419480d9,
                0xe110180000000000000015861c2df8784b69cad48c1500fd,
                0x3ece1c281c14090c0c60ef02975004f00090d1420000a3,
                0x7005b46a02cdb60000a6881403fb4e1a7af6f72523a80000,
                0xc0308001b65be1d3e4a026b100880003a3081ed2807e7314])))
            (.node
              (.leaf 1744 (packHex 0 [
                0x1312dd,
                0x6883836b7fb194e0178004cb23010004aa1106eeac45f1b6]))
              (.leaf 1745 (packHex 0 [
                0x400000,
                0x3cc8b55430a29c1633552706404f4016e807040,
                0x80d82c20dc558c540000741850029282d3623355676a8]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 1746 (packHex 0 [
                0x40000000000b7153ceddc8667c386080a,
                0x3c8f21833c84766c8906000000000000001e5e653236c7be,
                0xad9385160c0098002acd8e08002b2b02a327aedfd8080006,
                0x684040041e51e1d94f7992f7c0840003adedef2b89b62bce]))
              (.leaf 1747 0x1319695fe937ef1e14))
            (.node
              (.leaf 1748 (packHex 0 [
                0x5000000000001953f9,
                0x61272b0ca789db5d76718c220c2381209080000000000000,
                0x2208abdb3b0f9a41ec6d720d40af8036398e0c01d378cc8,
                0xac816d4e12801c0002968a0c00a82d40b7ece45f12080000,
                0xfc3060020bb2988a514c029640850002bd1d552e5d4fcddc]))
              (.leaf 1749 (packHex 0 [
                0x60,
                0x85209cc58ee50822a800047820500024d172593c2bfcc2c]))))
          (.node
            (.node
              (.leaf 1750 (packHex 0 [
                0x800,
                0x13dbd5f6cc641b37999e8327e472ca4d8c8bee78a,
                0xe0000000000013a921b82ff72194db6f1899224c2cb8233,
                0x6b1018000000000000013ad26951087dbcccd6f5041e019c,
                0x8dc81c2c1d15bbcb5dbc89ecb4c00760011d7182000460,
                0x6a687a54bd0e5c00011f0810003174ee7f81e9e92d200001,
                0x203080431520f9173599ada54088008ab7a564ab0da7ddda]))
              (.leaf 1751 (packHex 0 [
                0x8000000000001d,
                0x2321f9859eb907410dfbc0e2ac3768325c6920f82bcb8acd,
                0x1925acf8a4005f0013960c08001ef9560c5747a8e2780003,
                0xcc4040001b2bd668563c3f2280840007225e1f1cb2d000fa])))
            (.node
              (.leaf 1752 (packHex 0 [
                0xe00000000000c783e6da12ff7ed515b9b9c162ac3780328,
                0x3b121800000000000000c5ff8ec6edad24cca5c1c42281f0,
                0xc12a1c28947ffc36d217aafc737008a001715182001659,
                0x77cd1807e06ced00016108100046b61263fb3e9e82c80001,
                0x503080039adcf4eb2c375057c107000422c51b4c11e459de]))
              (.leaf 1753 0x2183605011e71ea22))))
        (.node
          (.node
            (.node
              (.leaf 1754 0x1000433110d630352d5c6)
              (.leaf 1755 (packHex 0 [
                0x80000000000000,
                0x84c3ad9e4fb2d8d0184419e16015f00abf2900c11fcb3407,
                0x717364adf7802f8006260a08002c3f1d3511485b1f680001,
                0xc0304000dcae5012a42de27fc084000464c3d674156a9760])))
            (.node
              (.leaf 1756 (packHex 0 [
                0x600000000000008d4832dd880fd2ecb76,
                0x26690c20ca006cdcc808001e63675a3ee532630000d40012,
                0xf450800379620e5902f20e76c10700025fe51327bb7b39dc]))
              (.leaf 1757 (packHex 0 [
                0x70000000000651f7397,
                0x9e9a14b85acb1a9a7d24c3b24591658a0c00000000000020,
                0x6028e663b0ebe9f88cf88a1b41da811c8290140000000000,
                0xb5c3d616a87d91c59b574077001c648c1005b1ebda4,
                0x69b40388f3001d8002d50a0c00168e9d20faceb57be80002,
                0x4030800348107b20503d1357c107001d920d9a3003665e48]))))
          (.node
            (.node
              (.leaf 1758 (packHex 0 [
                0x6000000000000510db,
                0xea6258af4d1552fbc2d0fa11dc0c1b7880a0000000000000,
                0xb4f51cacc40f26f8ee49a0b408b0024b98e100455483ab,
                0x10ab6f038b002180037b0a0c0079a8202548151169d00002,
                0xa030800366c8294715b05f3381060003d57b0f07a6c4300a]))
              (.leaf 1759 0x2dab0ec45fe01e684))
            (.node
              (.leaf 1760 (packHex 0 [
                0xc000000000002ebb21,
                0x1febb61efe788334c91621d101b44709140000000000000,
                0x9baa73929fa250ac55a26e0f40d080483d8e205163ccffd,
                0x75cb95ee94002e8005fb0a1c015ce6755302d89229580003,
                0xf440e0031cde75d4c8dfe462c10d000a4c352ede7cc7366a]))
              (.leaf 1761 (packHex 0 [
                0x600000000000d984e1,
                0xb9fef0d9268f16be5d31c62910307f8890a0000000000000,
                0x5e30242124c1f40e06b11ee1281160074bb0e104726ea3f2,
                0x7fc022722e803a8008c78c0c01feadcd9503591369c80005,
                0x484060007b96c7ba0259e282410600035887b20797210f2e])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 1762 (packHex 0 [
                0x140000000000001ed27adfaf6b8475bad5f114,
                0x32034201cb0e202411dbaa45c1c36ece73500a3001e29181,
                0x800985a15bc7093a1dc60000fd880c001e80c7c3fac7d820,
                0xd02060005bf57b8cc52c5f0f408500032584c5abcd078574]))
              (.leaf 1763 (packHex 0 [
                0xb0000000000a005,
                0xe7bc18b21ec84b1193f0d726a3f4c63c388a140000000000,
                0x2ec0097b33ae1dc47a35857ba29034302d8fb9224000000,
                0x94ec6013592f23f34d2f50c2b82b0014ceb204000,
                0x80f0ed2bf31264f5572e182e023600980a38,
                0x7277bbcb3256d1d9f9a7e00ea0022b630600239d74c74c8b,
                0xf6f6aa00600007ec2860035cc67afb4d1d5bb4a0000e7103,
                0x344668b3eca805b14d00001a061800121927087ea18f3d,
                0xa020c005a25cd340115e61e9c08b001071dc6bb3473b156e])))
            (.node
              (.leaf 1764 0)
              (.leaf 1765 (packHex 0 [
                0xa0000000000006a12b,
                0xcb246d7ec3bc07bad871481a1c16cc449100000000000000,
                0x21871fab9ff432e68a6fce0b808d8026080e1801688f2c0,
                0x97e580d56c80180001fb8a18006d9dd87dcd85656e580000,
                0xd030c000ab94e0f7ea4479c8808a0002abc2aee368b57328]))))
          (.node
            (.node
              (.leaf 1766 (packHex 0 [
                0xa0000000000001,
                0x756652e3732484c5a6898a61901a180e5e01011c364be621,
                0x5fc8d9daed8051800f188c0c006b109c3a81b95f05180007,
                0xec40600088824673e518056e410500029025821aab13424a]))
              (.leaf 1767 (packHex 0 [
                0x600000000001e780a5,
                0xb379ce251f657d1ae071c6292030a2c890a0000000000000,
                0x1edcd3de516f120316464212c1168074fe8e103295140c7,
                0x74120b37b3003a8008cb8c0c00469f2afd86c512ebc00005,
                0x48406000ba21bb7070651968c106000367a25b8556bac5d0])))
            (.node
              (.leaf 1768 (packHex 0 [
                0xc00000000000434aea,
                0xf32e1e92a31876320231621d201b5edc9140000000000000,
                0x8add606a6c3d0ad98aa40e0f40d10048758e20300fd522a,
                0x77e686059a802e8005fe8a1c00162528f9eae362f3180003,
                0xf440e0044d288ec14e2a8bef010d002d98e274396306e582]))
              (.leaf 1769 (packHex 0 [
                0x10000000000000051ada09c85,
                0xae8e7d72f1f4849043801bc1c38200029137fb25881bdccc])))))
        (.node
          (.node
            (.node
              (.leaf 1770 (packHex 0 [
                0x6000000000000a2212,
                0xd904b04d919164f09030fa11e80c2d1880a0000000000000,
                0x2ea8413d3822c4d6d5d4360b408b0024e48e1006a039ee7,
                0x5a0696336f802180037e0a0c00a43464dc38da395be00002,
                0xa43060020cef3586f49aed30c1060002cff47a0f978cee62]))
              (.leaf 1771 (packHex 0 [
                0x70000000000f4adc5d5,
                0xc2f392a6fce2ed423724e3b6c59cc10a0c00000000000021,
                0x77ac9e6545cd24eb72d6961b81dc811e6610140000000000,
                0x10a733a13ce6c6aa2543f4077801c8b8c1004bfc9a09,
                0x372143490e801d8002d80a0c0026f613fe5dac7cb2b80002,
                0x443060024ff09521cfb7ff9fc1070004ad1dbeaa0638174c])))
            (.node
              (.leaf 1772 (packHex 0 [
                0x600000000000002b23e20db6114182716,
                0x1fbd0c40cb006db0480800e9d9545c04181a8e6400d40013,
                0xc50800177c2a5ccac83887d01070007aafc9e4d3503a16a]))
              (.leaf 1773 (packHex 0 [
                0x300000000000001f55792b2e31d59e679,
                0x1e930b00b04056b548040079ce48464e3a00e37800c40010,
                0x485040018bec811cfdd130d3410300022fc45f0416b16802]))))
          (.node
            (.node
              (.leaf 1774 0xd103eef0653bbb07a)
              (.leaf 1775 (packHex 0 [
                0x200000,
                0x10685ad441ce3de6465d0b05a0460012a587020,
                0xb8c85a54600935fe40000681820004847b647ca206b54e])))
            (.node
              (.leaf 1776 (packHex 0 [
                0xe0000000000046a85a122f7e2d5ce0080106a2b037f8333,
                0x4d921800000000000003a753b1c419e3b980eb00742281f4,
                0xc35e1c29bb19fad049e055f02d5008b00174b182002af1,
                0xb150bb632c33390001630810002696bc7068416a6ca80001,
                0x50308007f7a1c145c86266f6c1070009099b8535800152d8]))
              (.leaf 1777 0x3e7f65da58d57fb10)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 1778 (packHex 0 [
                0xe0000000000009c494ae4b5589483b2809cb62502d2023c,
                0x6f101800000000000000d45e390b85266e701c31dc1e019f,
                0x8fac1c28af8a8b57a60e588edaa0077001207182002023,
                0x7ed0e96a8078990001218810007069bae43fb66ab5300001,
                0x203080001ea7ee92fbe7d2cfc08700031b8f3cb59f3dabf2]))
              (.leaf 1779 (packHex 0 [
                0x20,
                0x1e844d932de408c52c0006342010003e418c3c23ed8f192])))
            (.node
              (.leaf 1780 (packHex 0 [
                0x400000,
                0x161cdc0f6e2984684cdd9306c058801b8687060,
                0xf38e785901f92a092c00007e185000276b037d85eb70d86]))
              (.leaf 1781 (packHex 0 [
                0x651aac,
                0xd5e55393ec7dd2c01220031f4309000dff55e8a634c6000a]))))
          (.node
            (.node
              (.leaf 1782 (packHex 0 [
                0x200000,
                0x7286273ff60e0a00a287106204cc015c4c7020,
                0x258df7b50dd5f4b13c0000701820024fd27fe299caf1da0]))
              (.leaf 1783 0xa69692a1c12985296))
            (.node
              (.leaf 1784 (packHex 0 [
                0x200000,
                0x71bdbaf3aa5c398a5daf8b08c08080332587020,
                0x6fccfff402bee31edc0000ac18200058b018501993d4140]))
              (.leaf 1785 (packHex 0 [
                0x800,
                0x2b8b6d05d49f885d520cb38531c629183092349,
                0xe000000000000138cbb8eb93063cb6b8e5a8218819a00df,
                0x211018000000000000000ebffddd7e1447f9e1bdc4158100,
                0x40101c282b6daf26ffb7b0d5075004f00093214200272d,
                0x35558f8d9542d0000a8881000d3ad81ab113a6d66880000,
                0xc0308000fb4d2a35bc371c5e0088000886939049bb40ed3a])))))
        (.node
          (.node
            (.node
              (.leaf 1786 (packHex 0 [
                0x8000000000018ef1cbaf2330,
                0x9906b2af226f8e014321796ac481000cd5acff82890cac40]))
              (.leaf 1787 (packHex 0 [
                0x6000000000000005676e6c7d9198f,
                0xcbc7cee13011c80793b0e08001f51d78e4ba20dde80000c,
                0xd0404000618137be58d8b3f5410300039ca0066582c6008a])))
            (.node
              (.leaf 1788 (packHex 0 [
                0x100000000000077,
                0x214205e2a829dcc6a8cdc7a30c4278442c712199bee6e0aa,
                0x8700b25a8c006d00188f0c100078d363139581bb86180004,
                0x6c408000ac8f13652e78a94a4088000278983d0ad0551436]))
              (.leaf 1789 0x100024424e0a11422e07e)))
          (.node
            (.node
              (.leaf 1790 (packHex 0 [
                0x400000000001d1bc8cef7141cf0a5ad66,
                0x3031d62b04346a84906000000000000001e1d9ca289dbed,
                0x8c0988de0b00848021e90e0800192291e89ea9f32e000005,
                0x7c4040006d0cc1d97f6a5bdcc08400044fdf871e25409de6]))
              (.leaf 1791 (packHex 0 [
                0x20,
                0x1b085f1c475ee16bc000394201000362351622eaad5676])))
            (.node
              (.leaf 1792 (packHex 0 [
                0x100000000000035d95b8024e4f5b3103a8bf1e29034,
                0x2d504921c00000000000004008772625d43c0e7c647fc2,
                0x5022600e4f71c30000000000000001069b505abc62fd6413,
                0xe980b5002427182814f3f7d1dceed0cbad3003c0005b5142,
                0x8025e535fa9a458f5a240000730810004d18bbf74bd14b37,
                0xa820a003f2ce36530c278ec4c08800024bc14bc90920b138]))
              (.leaf 1793 (packHex 0 [
                0x10000000000000001302e1,
                0x5750b8679c62647019e005a68301000960314b8da0333d66])))))))

/-- Kernel-checked Algorithm 1 certificate for `1730 ≤ b ≤ 1793`. -/
theorem certChunk_027_ok : ∃ node : CertNode, verifyNode node 1730 1793 = true :=
  ⟨certChunk_027, by decide⟩

private def certChunk_028 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 1794 (packHex 0 [
                0x4000000000000000b07b345fad5b3396b06ea035c00c0,
                0x746020021291a76730912617410200040fe436e1a7ce4d54]))
              (.leaf 1795 (packHex 0 [
                0x1014cf,
                0x4a6f9bdb10f633600a20012de2810004b55e7bf86becdfd0])))
            (.node
              (.leaf 1796 (packHex 0 [
                0x100000000000000e0c0e01b2f,
                0x89a06b30a9e385204fc024ab640200034f1781322d2d8566]))
              (.leaf 1797 (packHex 0 [
                0x1800000000000004350e1c8ad,
                0xd5b65e61230584203b00162fe3830002b45a344eaa964a4e]))))
          (.node
            (.node
              (.leaf 1798 (packHex 0 [
                0x10064d,
                0x2e07257b2d89dee009e00120a2810003cfe2346bfdce80d2]))
              (.leaf 1799 (packHex 0 [
                0x300000000001b094c89c3649b76d984aa,
                0xfec31d62b4434ed3490464994d9852507b9341a801e4004a,
                0x5c6020004d70875aac7cb31841030002c7f619938167953e])))
            (.node
              (.leaf 1800 (packHex 0 [
                0x80000000000004,
                0x39c241bfa98de6a27bd721e1ec22e8174e0900d272e5288a,
                0x60241cdf70043000af98c080126f1c620fb752f60580002,
                0x943040029431ee2a2741878d008400594b8374acc366ea22]))
              (.leaf 1801 0x2072060552c43b99c))))
        (.node
          (.node
            (.node
              (.leaf 1802 (packHex 0 [
                0x6000000000001457c0,
                0xee7f74ecb62d453e1a71561bbc19392090a0000000000000,
                0x5f8d6a6a3c5e412942744a0ec0c88043a78e10105d5ac43,
                0x5bd63966f8802d0005ab8a0c002b7d279912e714f6980003,
                0xcc40600077b2e87050acb17c410600023561efeb9ad210c2]))
              (.leaf 1803 (packHex 0 [
                0x600000000000002ca97abf0f7cca1,
                0xb652e96e1281118071b90e08006a808de1b007084b98000c,
                0x48404000374b5887cd308608c1030004ecd55190bba62278])))
            (.node
              (.leaf 1804 (packHex 0 [
                0x1000000000000006ff73e9689,
                0x144ed3c861a583702d600e5b8382000250fe3bf040411a4e]))
              (.leaf 1805 (packHex 0 [
                0x140000000000,
                0x1b13545169a2d0d91440aa93c4705540411632020000000,
                0x1a47a55d92b31c327d5ff80f1003a08181800b54,
                0xc13a0e63ec413100019d880c0064f1715dc14e8a64f00000,
                0xb8306001bbf504c5fd74e9db40850003109ca3a7d237c54a]))))
          (.node
            (.node
              (.leaf 1806 (packHex 0 [
                0x120000000000187c916a0726a11,
                0x2eeb4fe17e235c4c5855eb912200000000000001dd9a4eb7,
                0x6f4ab8145e992f433836a01f05320380000000000000090c,
                0x210650c908947295ea831027200b3303860d68bd399db9ea,
                0x28c1a200e0002058305002d814344161fe432580002eb102,
                0x80083b17f167fb400e69000043061400749eca98a497baaa,
                0x820a001684a81433341edb5008900024350d36058e83e52]))
              (.leaf 1807 (packHex 0 [
                0x1744ef,
                0x277bf40509b08220170004a5430100041f494d12a0b60904])))
            (.node
              (.leaf 1808 (packHex 0 [
                0x3000000000000f7843ae78bdb3a855ae3,
                0x68db13c18e4150f789040e8e6325affe862595d401500028,
                0x385020025a577e5facf2eb6c4103000332cabffca7d25662]))
              (.leaf 1809 (packHex 0 [
                0x80000000000002bcff73d48e,
                0x7fc1145de0b386e077a0480d8401000717583f1f36dcd296]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 1810 (packHex 0 [
                0x10000000000000092f2041f9b,
                0xa63c9bf1550a857055e029806402000285bcf8a16f62dfec]))
              (.leaf 1811 (packHex 0 [
                0x6000000000000001c6920fa38e9a4,
                0xeb5452061000e100520f8e08008f093b4933479779c80009,
                0xe040400043faee48d372515c00830003dd4c112eec7ad05e])))
            (.node
              (.leaf 1812 (packHex 0 [
                0x300000000000002b86d144e95a1bdf246,
                0xc07f16c1e181ce8889040fa8c488773901e0a014017c0031,
                0xa85020028338b2f2e597b9ac8103000886c0390e4f65d29e]))
              (.leaf 1813 (packHex 0 [
                0x3000000000001ad104fa4ddc28c71b05c,
                0x7ec91621d041b31c890412284097ebdb26f9e2d40174002f,
                0xac50200113818082d31be2c5010300059b2171aae744c166]))))
          (.node
            (.node
              (.leaf 1814 (packHex 0 [
                0x800000000000070d1ef54c88,
                0xd067ff8261dc874080a0516444010002d1b2dc36e688d0f0]))
              (.leaf 1815 (packHex 0 [
                0x80000000000002,
                0x27b930f2e59c478a7011621a81c5810785900c786dccb89,
                0x2966c379e980398008750c080078bb4b0b5f58ea13300002,
                0x28304000a4c48cc8315938cd808400020d9055665570d186])))
            (.node
              (.leaf 1816 (packHex 0 [
                0x800000000000001c6d8f9aeb,
                0x5ed4b9bb6d3284303ba0169b23810005efd7867bfadf0e7a]))
              (.leaf 1817 (packHex 0 [
                0x106a6f,
                0x73163dad0b9cd12010000289a30100025f92deafdfc7636a])))))
        (.node
          (.node
            (.node
              (.leaf 1818 (packHex 0 [
                0x200000,
                0x29ae84ffa2c4b9cf7d50b05604040103347020,
                0x7c40ff872df14b234000060182000ee2b53bb3dc523484]))
              (.leaf 1819 (packHex 0 [
                0x800000000000005eff5b4877,
                0x3a12144063b84d048401f196381000335c7b6bb612bc6fe])))
            (.node
              (.leaf 1820 (packHex 0 [
                0xa000000000054093cd,
                0xb109d11f04f544a63c52563c685c49f8a100000000000000,
                0x1c2cc0ea2165ff78dc511461281158074480e1841a0ed56b,
                0x131d52d3dd80278004940a140105cb2b5749cc7db3280001,
                0x7030c00510a28f3f6fe8caffc08a0003cf39f1543342d176]))
              (.leaf 1821 0x2000ff6a32c4674656e76)))
          (.node
            (.node
              (.leaf 1822 0x741e6836798110c28)
              (.leaf 1823 (packHex 0 [
                0x1003fe,
                0x86b541d67fdd7f40070000a58281000275de5999015913cc])))
            (.node
              (.leaf 1824 (packHex 0 [
                0x6000000000003b3f9e,
                0x27cd624490fb90985db19222bc24b0c090a0000000000000,
                0x13e56b819a6fd6fb70f815a10c0f1805c6c8e10546f87672,
                0xb79fc8b65380348007468c0c0081f34c87ccd7cf97b80004,
                0x94406000bb321f99ef2f7b2f410600035fb48c5ba4121a7c]))
              (.leaf 1825 (packHex 0 [
                0x600000000000b315598b2a692e4afdc60,
                0x443d1a0247c27d4709081a3d1b9cb8ffe0299eb401b0003d,
                0x78606003081079047ab1c20d0106000262d407a12d2af20e])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 1826 (packHex 0 [
                0x3000000000033d34bfc596ae686335bd7,
                0xab0f1da2b983596709047bbd2c360228335dd5f001e8004a,
                0xe86020009a1bc8cb4f6c8cc98103000a4229ceb7eb258b3e]))
              (.leaf 1827 (packHex 0 [
                0x500000000002b66908,
                0xd61dc3a01db61661b931fa2fe43eaf689080000000000000,
                0x1fb01f3560a7918a11b7a761040e68055528e0c05c188452,
                0x1d0d5d7d1780228003a10a080029c1222e65c26ddb880001,
                0x3c3040003f8827e293764af140850002c974e40b0db389b0])))
            (.node
              (.leaf 1828 0x100029156c658d2089092)
              (.leaf 1829 0x20025a46220d2ea0ab6e0)))
          (.node
            (.node
              (.leaf 1830 (packHex 0 [
                0x40000000000121756b07a979c54ae5c5b,
                0x26811ce2a3c32d5dc9060000000000000004d6e285d60f78,
                0x36f871ca0ac08280211c8e0800129bbf2f05325b74480005,
                0x64404000ad5f7de6dc180791c0840002b3aac4812c6ef02a]))
              (.leaf 1831 0x62bfc94937eb635c2))
            (.node
              (.leaf 1832 (packHex 0 [
                0x10000000000000737d92987ea926ade,
                0x163f1de21827701c972901800000000000000094272c875d,
                0xd9a1d294ac049800cc90c1400b0a06cdb46709416b00002,
                0xd830a0034f618524b99fa7d280890005f8a8ca3188e776d8]))
              (.leaf 1833 (packHex 0 [
                0x30000000000188ce3c0a2fd21b21e6e39,
                0x5ffb22035004a372c9042c9d695df697dc4bc1a0022c005d,
                0x10602000e7868dfb32ae0e0841030002de0aef8270241726])))))
        (.node
          (.node
            (.node
              (.leaf 1834 (packHex 0 [
                0x80000000000003e3c38d0829,
                0xfc4a2f6cbfeb8600636034ef64010004a7f1ea94a11e0706]))
              (.leaf 1835 (packHex 0 [
                0x200000,
                0x5ea0aeed6c101b832f4743f311014140eba488020,
                0xf06c732ea2a19e5740001721820004400422171d430986])))
            (.node
              (.leaf 1836 (packHex 0 [
                0x200f22,
                0x8fec1d72a7948560076000b282830002cf68183a17c3ac72]))
              (.leaf 1837 0x20010c72089fa990e1c82)))
          (.node
            (.node
              (.leaf 1838 (packHex 0 [
                0x106aff,
                0xa0bb73c9d6783b401020028e03010003585f5ebb64318936]))
              (.leaf 1839 (packHex 0 [
                0x22cbf2377329cc485209e05c04800138047020,
                0xf6994ca00348878ec00006a18200036d6d05fefabd9d7e])))
            (.node
              (.leaf 1840 (packHex 0 [
                0x300000000000656d5fbafbd7da962d31f,
                0xed211b426d82c36889049b29f9ce6c2531b815e401c40041,
                0xe0602002d018d740c16d8a6e41030006fbf0e9422f5bd466]))
              (.leaf 1841 (packHex 0 [
                0x80000000000001b076fb27ab,
                0x43fa3f989395860063a0352da40100042af1221a05b2d1ce]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 1842 (packHex 0 [
                0x200000,
                0x27ffc247f96618af503253f231a6250028c4689020,
                0x2262e38b36f5c9dd58000268202002cccf0b079bf559a02]))
              (.leaf 1843 (packHex 0 [
                0x11eec3,
                0x1658120a2fc02ee01280033bc3010007e15b5e91802faf7a])))
            (.node
              (.leaf 1844 (packHex 0 [
                0x10000000000000003714ceb09,
                0xa7266aff007782d022e00949c38200027d62a1fca6cfbbc2]))
              (.leaf 1845 (packHex 0 [
                0x18000000000003a6b7ebcae2e2fdaf7,
                0xdf1093e2e03d383b743122400000000000000069bb782cd1,
                0x3dbf72cbffc0668016220c1c016ea1252d8cb9f00fc80004,
                0x1c40e001f423631d054b6e6c408c0002bd35c639f558aa70]))))
          (.node
            (.node
              (.leaf 1846 (packHex 0 [
                0x800000000000001156c0f9f9,
                0x18e4931726983a030e01035e3810002e286df0ac97a68ba]))
              (.leaf 1847 (packHex 0 [
                0x1400000000000011b552ad70b14cc936b1ee34,
                0x33836701eca620233a53223eaf9cee1892d00a8001fdd181,
                0x800f10fee9d015616819000107880c01226f6f8de94dd224,
                0x482060001e685ee8081636828085000c245be2274e918d9e])))
            (.node
              (.leaf 1848 (packHex 0 [
                0xb00000000009604,
                0x5f30ba284a2c3b57c2232528042586be7eca140000000000,
                0x14ecbbd74923451b9ec8d5cf62a4367030e509224000000,
                0xea3fe01cfe42ab2cdf1d0942c82ca01627c204000,
                0x4a7082a1723d80e5ac14b82f024a00a0a038,
                0x715673799c5372be037fe00f0002464306004c8ddbf3438d,
                0x2525e8006200083e2860030aad2a2d157d7d2320000ef103,
                0x98dda592dc5ecb70500001b0618006299e3c02af681ce,
                0xb020c002e85bd757582328d7c08b3e9c8398c53f2a1dd876]))
              (.leaf 1849 0))))
        (.node
          (.node
            (.node
              (.leaf 1850 (packHex 0 [
                0xa0000000000011bce6,
                0xc0f855a5e7dbfc3673f1521b3c1877089100000000000000,
                0x2d80c6f9d95f0f31f864360bc09280282d8e18009c88020,
                0xd7d36921b3001880020f8a1800a51f02e578897175800000,
                0xd830c00077660c507edb7da6c08a000411d1fbd94317b724]))
              (.leaf 1851 (packHex 0 [
                0xa0000000000002,
                0x80dff44e7c9959807c6b4b619c1b380f6ae1010b508904e9,
                0x43ffc438918054000ff28c0c00ea10e412894a319ac80008,
                0x3c4060044559a297b85d7aab010500077b9884ea54dc24da])))
            (.node
              (.leaf 1852 0x10002864c710b723b7fe6)
              (.leaf 1853 (packHex 0 [
                0xc00000,
                0x905d40a92078d5449c5d923b51701eac1dd59890e0,
                0x109b4bd38541c64e0400021020d0146fa4b83bc78f42ad8]))))
          (.node
            (.node
              (.leaf 1854 (packHex 0 [
                0x200000,
                0x6e70835e963508300a1fbadc11d02a503300f09020,
                0x12a2c681b2ff5f9a7c0002b22020004a02efd44ec3b599c]))
              (.leaf 1855 (packHex 0 [
                0x47326ea99931b6507714802b40086,
                0x86020005993027b91c596f80102000a46c79e6d8ef5198e])))
            (.node
              (.leaf 1856 (packHex 0 [
                0x400000,
                0x2dba8aa2b8fc8a318fe8f4d0a409fc0499dc7040,
                0x1173ee00c401094b80000ce18400044a68ec851126df2e]))
              (.leaf 1857 (packHex 0 [
                0x8000000000000a4a33479833,
                0x1ae4bbc46e098880a020753624010002e79c095972d1f956])))))))

/-- Kernel-checked Algorithm 1 certificate for `1794 ≤ b ≤ 1857`. -/
theorem certChunk_028_ok : ∃ node : CertNode, verifyNode node 1794 1857 = true :=
  ⟨certChunk_028, by decide⟩

private def certChunk_029 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 1858 (packHex 0 [
                0x200000,
                0x1035fd776ea661f919909be30f411580b8a708020,
                0x14948c7420defcbda00001481820002ff2910fb1391192a]))
              (.leaf 1859 (packHex 0 [
                0x200000,
                0xf606f9b0ab082cc792951eb0e8100c0a23f48020,
                0x109c9baf5b136c7a1c00013218200028ba905292fc9735a])))
            (.node
              (.leaf 1860 (packHex 0 [
                0x80000000000002,
                0x7f5cf32012445facdf6ce661b41d60117df100c1e3c3aa69,
                0xfecc1c9b0e803b0008d68c08002b658f5aa87975caf80002,
                0x38304000166c252e53d27e6280840002d320beb2865ee19a]))
              (.leaf 1861 (packHex 0 [
                0x100000000000048ca37a38829,
                0xfa6b9930accb89e0c700a864848200032aae3d81439ca856]))))
          (.node
            (.node
              (.leaf 1862 (packHex 0 [
                0x400,
                0x338e198a42919aec3b9d6039800d6e06020,
                0x58f6fd5cd5a2a6cc000058182000591405b4dc387b8d0]))
              (.leaf 1863 (packHex 0 [
                0x200000,
                0x502ba2187ea563be5ec5b99b91bc27d42e1a409020,
                0x14c97b60d52ec8a5c0000290202000408d75585d5e3da2a])))
            (.node
              (.leaf 1864 (packHex 0 [
                0x200000,
                0x19b292539df98b39742aff9d10412d40d3c348020,
                0x84b5794bb0ac090e000015e18200076cf22e02d09e0616]))
              (.leaf 1865 (packHex 0 [
                0x200151,
                0xd9027b00234e97200580006e22830006134547e3f51c13f2])))))
        (.node
          (.node
            (.node
              (.leaf 1866 (packHex 0 [
                0x80000000000000,
                0x5273ac860859ba102deb3ce1ac1ce01103a100c1083f471b,
                0x8aa16c7c09803a0008a80c080007d81673df853661880002,
                0x30304000e55c2a74b06d06f7c0840003365c1eba6839df9c]))
              (.leaf 1867 (packHex 0 [
                0x8000000000000054fe54dee5,
                0x8fcdc0af8533854052a026f304010002eb015e9ef5653bc0])))
            (.node
              (.leaf 1868 (packHex 0 [
                0x20eb4f,
                0x8dbbcab22a5492400bc00186c2830002c2a8b69ae620e356]))
              (.leaf 1869 (packHex 0 [
                0x30d0a0,
                0x30faf8b7065dece00d0001ca02840002368896440902e060]))))
          (.node
            (.node
              (.leaf 1870 (packHex 0 [
                0x400,
                0x8f2f141b2c414a4113cfe04000101906020,
                0x38d26bef68dddae180000601820009ea2974639a1082be]))
              (.leaf 1871 0x36ad4678228b1ba0e6))
            (.node
              (.leaf 1872 (packHex 0 [
                0x600000000000017133,
                0x44fe0d324d999b1bb6b11014040ea55480a0000000000000,
                0x15fc2ae03047f601c5d4ee0c0098802af68e100743a45a2,
                0xdfca22fb7380240003f00a0c0045a4ac765fb8d54a700002,
                0xe0306009214c3a31c88c2aa9c1060002999c7949148231ae]))
              (.leaf 1873 0x40d412daa80b5b516)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 1874 (packHex 0 [
                0x200000,
                0x2b46c3290793158e2477305804240110b47020,
                0x214cd5d306aedb07bc0000621820002e0f86cc4bdc00416]))
              (.leaf 1875 (packHex 0 [
                0x200000,
                0x1df2b056d9778e8c12b7fb70a409ec048e2c7020,
                0x1020d9bcafa2f789400000ce1820004d83bd92186539f88])))
            (.node
              (.leaf 1876 (packHex 0 [
                0x6000000000000004956062a6c11bf,
                0xc9fd93be0f80d7804c4f8e0800419f5e635ad1b5b9280009,
                0x6440400f9367f5bfacd50072808300077bc31e35b83bed50]))
              (.leaf 1877 (packHex 0 [
                0x30000000000023c4a1a7e91b1,
                0x177826c8aca48a30ce40b29ea486006c3b6d489b1146d038]))))
          (.node
            (.node
              (.leaf 1878 (packHex 0 [
                0x80000000000001,
                0x6732d39ad3b7506a8d318be1c41ed812fdc100cc932cb559,
                0xf963f1eec3803d0009658c080012881adf565ef753100002,
                0x5030400119079a7c32357aadc0840005c80ad2078ab41c0e]))
              (.leaf 1879 0x40f71bc501ae36d86))
            (.node
              (.leaf 1880 (packHex 0 [
                0xa0000000000000,
                0xc98383b76dcebb0b3ddaba618018d80d3d110114fc995b1f,
                0x3561a6d148804e000e1c8c0c0010f6f7d5df9bcca9a00007,
                0x84406000d7102bb6ee4cd0cd4105000258749c537047485e]))
              (.leaf 1881 (packHex 0 [
                0x200000,
                0x6a407fce1f5b5202c16f8435b19222b424a6e49020,
                0xba7e0bc94df2f56d40002482020002e79fe105de882a3e])))))
        (.node
          (.node
            (.node
              (.leaf 1882 (packHex 0 [
                0x400000,
                0x36c196d5734704424f8f9906004bc0153587060,
                0xa912c4f56bd9d1eb6400006e1850003ed412d55a7f88e72]))
              (.leaf 1883 (packHex 0 [
                0x500000000001128d44,
                0x19d6be08930d305e9f920631704213d09080000000000000,
                0xc8c3e9ec7c420a3bed7d761080ec0058e80e0c059cb84c2,
                0x185d9f281c80230003bd0a08004725093a1d8ef0f2c80001,
                0x40304001123defee61a46701c08500032e6b06951b614c42])))
            (.node
              (.leaf 1884 (packHex 0 [
                0x4d0d0a62f452f6da7ef9c02c4008b,
                0x3c6020013a68867484ea42e0c1020004e13761dfe60af270]))
              (.leaf 1885 (packHex 0 [
                0x700000000002dd0e166,
                0x728203a85d5c131f4f2603db05f93d0a0c00000000000009,
                0xf53d3783706d0d0bcd61ae1c01eb812dae90140000000000,
                0xacbdb4976199441b9650c07a801dc18c10040b210c1,
                0xa3509607e4801e8002ef0a0c0053bbe0b99617cef7500002,
                0x503080045d8630b2f3482ee041070008393ccfc0bddd9c4e]))))
          (.node
            (.node
              (.leaf 1886 (packHex 0 [
                0x6000000000000000d7a277eb22669,
                0x1d94e0d00aa0033598e0801f223567754e5578ea80007,
                0x34404000d903e7574f67955900830002b3f8a5bc70e29ba6]))
              (.leaf 1887 (packHex 0 [
                0x80000000000000,
                0x26a64af68335266809c20b213812a0082e48e0c052ddb95e,
                0x5dee31c8af802a0004fe8a08000d5d5d4bb52c4de1580001,
                0x8430400055812dcd861b684e4084000bcc4dbb66bed9dd58])))
            (.node
              (.leaf 1888 (packHex 0 [
                0x200ac3,
                0xa3142c663db187600600008062830005b823bcfeaaa076d6]))
              (.leaf 1889 0x10003a8c41510351770cc))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 1890 (packHex 0 [
                0x4000000000032591ddd3c9ebb5331f401,
                0x57072663ea8621990a06000000000000001d7aee0b754e1c,
                0xc2d191ca0d40af0036238e0802281a890cdca49e4f880007,
                0x78404000d7b239d59cf017d5c084000da1c030e648b0a4ba]))
              (.leaf 1891 (packHex 0 [
                0x80000000000004cf073c96c1,
                0x1b47e3555def8740812051d804010128b4c1ce2c6aba72f0])))
            (.node
              (.leaf 1892 (packHex 0 [
                0x120000000000020d95819e76887,
                0x26e47b5deb23744f405b6af922000000000000010a7210e9,
                0x7ba83e75a25934c350387020c012038000000000000019b1,
                0x9141bf60aef2e8b4f832028400bbb838632c873fc14de55,
                0xf4186600e40021a0305002a0adfb8ef62c1c8a6000302102,
                0x800a5d20f209aa9c72ff000045061400d86e71af085a3569,
                0xd820a001c4ed1d5187a989e5408900078ff7447e02c9b3ba]))
              (.leaf 1893 (packHex 0 [
                0x500000000000215e47,
                0x9e695742a16a573df051a6251428e82c9080000000000000,
                0x2e1458cf98af351209951e0e00bb803c918e0c0225befa3,
                0x191ed91348801d8002cd0a0c008e2e2cbe67ac856e980001,
                0x8306001e826d7388ad5c72480850002eaaca71dd508286c]))))
          (.node
            (.node
              (.leaf 1894 0x21faa9fbd5155b476)
              (.leaf 1895 (packHex 0 [
                0x200000,
                0x24b60b5eb7c5876eb1c1bb072060801fcec7020,
                0x178e2fc7873f4bb74400008818200034905819614e8875e])))
            (.node
              (.leaf 1896 (packHex 0 [
                0x600000000000001eca6d4af4712b4,
                0xf7b2dab6120108806b738e08002a50a7c5e84a1d2608000b,
                0xc84040007cded0711dacd5c7810300094a8781a7abe8a47e]))
              (.leaf 1897 (packHex 0 [
                0x80000000000057b76fb4f6d94a833b,
                0xaa56c16308423043b3b120c0000000000000005657bacc39,
                0x950f12ca07c06c80185f0c08008a613094a34abdb9b80004,
                0x6040400118f56bc0d211fed7c0840006d991f32a22c0f0ae])))))
        (.node
          (.node
            (.node
              (.leaf 1898 (packHex 0 [
                0x800000000000000091e5a940a61ab7bf7e24e032000aa,
                0xbc60600189e3413c2a197f4ec1050007875f42a486ed27fe]))
              (.leaf 1899 (packHex 0 [
                0x100170,
                0x880c000d7f26d260068000920281000301cebea44b363646])))
            (.node
              (.leaf 1900 (packHex 0 [
                0x800000000002a1cc08f9a3a05648bd,
                0xd27f2c638c527861a93920c0000000000000022b7fb8bd68,
                0xe56a31c263c0800020138c080018f78b8b98fa015ba80005,
                0x44404000520ca9898a53fd23808400026f8043f2910c9ba8]))
              (.leaf 1901 (packHex 0 [
                0xc000000000000001c04df2af72753,
                0x893227960d40ac8034be8e1000651182db6bd6c675380007,
                0x5440800090587521acdb4220c08700033c9f2bbeb12a4152]))))
          (.node
            (.node
              (.leaf 1902 (packHex 0 [
                0x300000000000a494330ffc871f73eab7f,
                0x243d1ca297c3159809041540939487086bffdfc401d80046,
                0xc060200131a9b6a6b3df5a9f0103000c8d71084bfae9e254]))
              (.leaf 1903 (packHex 0 [
                0x200000,
                0x3cecb142ac3b5877435aef4b0fe12480c96f08020,
                0x239772474caed82fa400015618200026eb9ace405ed56f2])))
            (.node
              (.leaf 1904 (packHex 0 [
                0x8000000000000f,
                0xf79f8647e7fd9e6648f86f62642f3826904900deb6bb35c7,
                0xd0b580085b8054000ffa0c080161549020bd9afdbf400003,
                0x4c404000b19aadb20e71741b408400023039cd6fd1f31d58]))
              (.leaf 1905 (packHex 0 [
                0x200000,
                0x922cdc0eaf986af5ba58bfa1120831c842d9fc9020,
                0x1ffea5611d4db1e84c00031420200033793aacd85478a4c]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 1906 (packHex 0 [
                0x1000000000005917ed63e4a5b,
                0x702931d0a3a790418e22169ca4820006bd9c731472d9d96e]))
              (.leaf 1907 (packHex 0 [
                0x80000000000001,
                0x205c9ead619ef144aa9c20e1c41f3013557900c45b712107,
                0x402667222a003d8009848c0800289d32c20d2456bd180002,
                0x54304002b91e2091a84741eb408400024fedd0578cbaa5b6])))
            (.node
              (.leaf 1908 (packHex 0 [
                0x200000,
                0xa4cce7cdcf1c9fd5495261dd91ec2df83a88649020,
                0xa523c2b817b4fdb5c0002e02020023d9dd00acf52e48a8]))
              (.leaf 1909 (packHex 0 [
                0x200000,
                0x7cb2babd4cb9956c56ce89f51521b441885cc9020,
                0x16687dd0004938f740001dc2020002030f05649a674494]))))
          (.node
            (.node
              (.leaf 1910 (packHex 0 [
                0x3000000000000012636fa9d247cebc57c,
                0x1b8b0a80a4804d34c80400785626b2982e14abc000b8000f,
                0x50400150433ade780c5e220103002a6e213cfabec8f1aa]))
              (.leaf 1911 (packHex 0 [
                0x4000000000016c3bcb8232b51d0132baa,
                0x9531dc2bd4360ec890600000000000000071ffc62d1ffb6,
                0x47e1439e0b008600229c0e080069b648f4f55b0f14f80005,
                0x884040001a522dd544def1b240840002bce8302444f83afa])))
            (.node
              (.leaf 1912 (packHex 0 [
                0x800000000000000481ee31ab,
                0xd27409d6d9cc82f025200a3fa3810003b96bdc98c7f15a5c]))
              (.leaf 1913 0x1002213411262cc790a96))))
        (.node
          (.node
            (.node
              (.leaf 1914 (packHex 0 [
                0x800,
                0x123a8d8d13f8f2deb2a16c199b1d62b2834b0c09,
                0xe0000000000000d0b43f71bbe0900bc1b74f61981ab80ef,
                0x4110180000000000000022ffd693f3ecd1c41ac564160109,
                0x43e61c2815cf5da6a912de6cb6300520009a21420034fb,
                0x464c144e4e2b210000ae88100191632979e7cfc3bc280000,
                0xc43080003bcdfb992bfc7e15408800023d7c40f320daffbc]))
              (.leaf 1915 (packHex 0 [
                0x8000000000000b38942e6717,
                0x371fd7b7926f878086e058122401000255bdcfaa18a01634])))
            (.node
              (.leaf 1916 (packHex 0 [
                0x20cb91,
                0x5e9cf8e05f5d66000f000248230300056bb3626def2cba2e]))
              (.leaf 1917 (packHex 0 [
                0x600000000000000b6ce80b84eee12,
                0xfb5d739e120109006bb98e08003c106f08a1c87f9c30000b,
                0xcc4040011c56810d35c6b91441030007ec1553dae9d842b6]))))
          (.node
            (.node
              (.leaf 1918 (packHex 0 [
                0x3000000000000088789399987830b7cf9,
                0xa7790c80d14073760804010d92fb5e8597f102dc00d80013,
                0xa0504001552d826f3972a1d301030003a5fc9f69e17ae5e6]))
              (.leaf 1919 (packHex 0 [
                0x20,
                0x19c2476c7ed98d3ecc0005f220100028a2e785ac52fcce8])))
            (.node
              (.leaf 1920 (packHex 0 [
                0xc000000000000001f38b2fba0ba06,
                0x3b9420060e80c280405a8e1000145b2a02553bf9b7d00008,
                0x5c40800111aa2e63504ab4ea40870002e07ee6f77326b3bc]))
              (.leaf 1921 0x100083ea0dfb9961b38b6))))))

/-- Kernel-checked Algorithm 1 certificate for `1858 ≤ b ≤ 1921`. -/
theorem certChunk_029_ok : ∃ node : CertNode, verifyNode node 1858 1921 = true :=
  ⟨certChunk_029, by decide⟩

end Papers.arxiv_2406_06191
