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
# Algorithm 1 Kernel-Checked Certificate Part 07 (`1026 ≤ b ≤ 1217`)

Kernel-verified (`by decide`, zero `native_decide`) Algorithm 1 range-search certificates for
`1026 ≤ b ≤ 1217`.
-/

@[expose] public section

namespace Papers.arxiv_2406_06191

private def certChunk_016 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 1026 (packHex 0 [
                0x6000000000019810e9,
                0x9164aaff2318f48a9371a424c8286210a0a0000000000000,
                0x214fbd3f4b86df98fa8dae21181000065b990102b92869b4,
                0xc2c56de7c080378008018c0c00457998ace0d27607180005,
                0x8406000d26790210d9484a041060008852a9bf8433ffe08]))
              (.leaf 1027 (packHex 0 [
                0x200000,
                0x825cc7def3d1c3ca32160309a092803fa108020,
                0x45c2a9a8b0dfe56f40000ca182000e8f87b70913b4fe3a])))
            (.node
              (.leaf 1028 (packHex 0 [
                0xc0000000000003862d,
                0x19402a93c3f267415890e810040a1cb89140000000000000,
                0xe1d3887ff9c191cc64fb20ac0800020150e20092fb494a,
                0x9327cef534802000032e0a1c0048c6c716cf5cab52980002,
                0x84410008b5d29ae612140ddf810d00022782c6162d96f972]))
              (.leaf 1029 (packHex 0 [
                0x1800000000000000125e9b1f3,
                0xb2f140689a9382101680047423840017e364065324d701a0]))))
          (.node
            (.node
              (.leaf 1030 (packHex 0 [
                0x102573,
                0xeddbe2ac69452ea008c000edc28100027a4884142ba5734e]))
              (.leaf 1031 (packHex 0 [
                0x8000000000000000ee1d93d3,
                0xf10c66ebd87682b020e0086403810004a49cb59c8a75e478])))
            (.node
              (.leaf 1032 (packHex 0 [
                0x700,
                0xb90d43a9d1df51e385a4c433138185c1451009,
                0xc0000000000000104cdfe29398f27394ad5ce1000df8051,
                0x29101497b8bafe07be3683ec28040000a218c1000c153703,
                0xbe541f380c80120001438a100017fbe6cd10d38fe1380001,
                0x40308001812e6201e8d7aa3b8107000358819ab0c2a7c834]))
              (.leaf 1033 0x10004a1edfcda201e4d16))))
        (.node
          (.node
            (.node
              (.leaf 1034 (packHex 0 [
                0x80000000000002,
                0xd02115edfa239185e7888a1c41f3013502120c96323c869,
                0xc0cd249e43003e8009c18c080002e412fb08c44a7d900002,
                0x74404000976a3b9c0e0e14ab40840002fd814c1ee89027ca]))
              (.leaf 1035 (packHex 0 [
                0xc00000000000ad05dca3ac9bd615da9adbeee38c5,
                0x248615351414000000000000044ae8c8847ba4fd41163fac,
                0x25823200ed9a2021b58a74d3a481406cb9a0078001220181,
                0x80120c5c37c2e4c3dea50000b1080c00f611a5f55a55711b,
                0x18206000777670c59214c2cd80860002d0b835f724a6a044])))
            (.node
              (.leaf 1036 (packHex 0 [
                0x3000000000000122801241b0444ac9fad,
                0x715f11c1550104194904064a197aaeaa3561a83401340022,
                0xe86020016035f906bfb548d0c103001c5b842c741b36d1c6]))
              (.leaf 1037 (packHex 0 [
                0x61b238,
                0xb4cb89171a96d8600de001fd4309000366ac169c1610d13a]))))
          (.node
            (.node
              (.leaf 1038 (packHex 0 [
                0x200000,
                0x255fb5b9786d2c9b3995305203dc00f1487020,
                0x1201529fc20c3ac20800006218200020ee9c0757d353068]))
              (.leaf 1039 0x22d496b828d90c96a))
            (.node
              (.leaf 1040 (packHex 0 [
                0x800,
                0x2028c9938f80fcacf8dc51da715a1c2819dcf09,
                0xe00000000000002a91d70c468f03a578e47d61381288082,
                0x11018000000000000000543c66c5ef5615e47453c1180c3,
                0x28d71c2817147e42620e96e633d004000066a142809b7b,
                0x27d2bfa38e123e0000808814016da1d5b5b4df80d1180000,
                0xa03080008d079c75c3e49e448088000548bcb40b7c57194c]))
              (.leaf 1041 (packHex 0 [
                0x8000000000000001fdb132ac,
                0x60b303cfc0f82c0220008dc03810003745c4d6462b391fe]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 1042 (packHex 0 [
                0x600000000000376d259ea6ded0b369174,
                0x12331561b9018f7bc90830d21f69e4e43f188a58016c002e,
                0x7460600016c5c8b583fb54b201060002fe2957909041ba82]))
              (.leaf 1043 (packHex 0 [
                0x30000000000000d861fca63b129b6490c,
                0x92a70f010e80b0eb090404291ad8423be582f5c80108001a,
                0xfc5040037f226769f7bfb8a341030003fc755c0ba542137a])))
            (.node
              (.leaf 1044 (packHex 0 [
                0x200000,
                0x1b7532d83421642cb7477a50ac0a940510648020,
                0x1df36cf8b1e59512240000e41820011d6d0968e8df40082]))
              (.leaf 1045 (packHex 0 [
                0x900000000000007f390af1919531be550,
                0x1b3b0da0eb008bd9480c01afa2287bc557d1836c00f00017,
                0x1050a002a5b76eda36b3ef02810a00022f01f55db0541d46]))))
          (.node
            (.node
              (.leaf 1046 (packHex 0 [
                0x1028fd,
                0x223a3ba4bd3df2200bc00187e3010005390756ebe19de756]))
              (.leaf 1047 (packHex 0 [
                0x30000000000000044389b875501d9fc85,
                0x43430820720029ed0804000fe39ec82031b8020c0094000a,
                0x5450400067700b041453f38f810300026c4fc845e27d1f9a])))
            (.node
              (.leaf 1048 (packHex 0 [
                0x200000,
                0xbda47eff3b9accf61997cf090084c0361f08020,
                0x793f87d5035e7b00d40000ba1820006a3a03ec18ca3fc94]))
              (.leaf 1049 0x1000baa45dc387df49322))))
        (.node
          (.node
            (.node
              (.leaf 1050 (packHex 0 [
                0x80000000000000,
                0x2216bec14485ac73e88f4d2140135008b26900c1d9373d62,
                0x95c7f5e100802b80055c0c08001216d35c65e62c14d00001,
                0xa4304002c412c6d4c45aabecc084000313e10ab45e4c693a]))
              (.leaf 1051 0x25d8597bbc761ee06))
            (.node
              (.leaf 1052 (packHex 0 [
                0x200077,
                0xa69a91051a3616004a00053828300028a548b6406fc8822]))
              (.leaf 1053 (packHex 0 [
                0x60000000000002f7a2,
                0x4c4ffcb89d9e354542111a1534101eac90a0000000000000,
                0xe3a95156d214722b4579e0c80a1802f498e1009b469c21,
                0xca8f4c1a0180268004558c0c007e825e8f772415afb80003,
                0x2c406005cc8f2591d0a73948410600085ff4056fc19bc9d2]))))
          (.node
            (.node
              (.leaf 1054 (packHex 0 [
                0x8000000000000005350ea73e,
                0x4eb90c4eb9c183702d800e6f63810008160b417af4c1d3e4]))
              (.leaf 1055 (packHex 0 [
                0x1400000000000013955e8f485054eec1a844cc320349,
                0x1d18920215ffbbc2da36a9fa5c5b00a5001f061818015ab,
                0xcbc490490dee16000108880c0006eac7831acce20be80000,
                0x8c306005966ce966230d8b52c08500025273bedb40efe1b4])))
            (.node
              (.leaf 1056 (packHex 0 [
                0x12000000000002550d1d8227a8a,
                0x3cb8a3f04be27831b02a037122000000000000007ca51d7e,
                0xafdce592ffe508c278258010966203800000000000000178,
                0x96205a604c2e4c23ff82701c60068c83860572240e0a9dd9,
                0xa3140a00aa0014ae306014d4a8d6617feb33afe00020a102,
                0x8001ae68af373f236c940000338614001b0df40b17d36d9d,
                0xb820c010c36415a235060a60c089000504a4faf340cefa76]))
              (.leaf 1057 (packHex 0 [
                0x80000000000001047c0bafb3,
                0x71926dd45bbf86606b003bdcc40100037584ec3d90d2f776])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 1058 (packHex 0 [
                0x200000,
                0xd9441d370cbb665ea0829509a091803ee588020,
                0xb2491c8ad110c57bc0000c81820002a120f2865447a37c]))
              (.leaf 1059 (packHex 0 [
                0x200000,
                0x25eaae28adc8ca679826f94971cc29d4320290a020,
                0x2f988a1d59e1f2bac0002cc20200028e505b4b31085738])))
            (.node
              (.leaf 1060 (packHex 0 [
                0x400000,
                0x195c40080aa9669d1d4e85082073402aaf08040,
                0x1431f2485f238dd9340000a41850002850918bec3a773dc]))
              (.leaf 1061 0x30006b4782fdd9720aed4)))
          (.node
            (.node
              (.leaf 1062 (packHex 0 [
                0x300000000000009cf695db27487590221,
                0xeb730b60b8c05dd5c804002fc6b938ac9efb4ba400cc0011,
                0xa8504000e8dd68824e6946d901030002e637aef398f2b596]))
              (.leaf 1063 (packHex 0 [
                0x8000000000000005b4b360f9,
                0x583e03a6e96d832027e00b97a3810002af7aa21258e74c16])))
            (.node
              (.leaf 1064 (packHex 0 [
                0x60000000000004e137,
                0xc5e93f8df657214b74b128169811ed3c90a0000000000000,
                0x30a155a7805d6b09ce567a0d00aa8033a68e10087524d8e,
                0x3328473d0400280004a68c0c007a42b17ca45bd53c080003,
                0x58406000016406929795e8d741060003d8875b7774b5c0a6]))
              (.leaf 1065 (packHex 0 [
                0x200000,
                0xe7ffa4f7cef796aa70b29086078802e0708020,
                0x7c06b5880144098f40000aa1820003ba66627cbfecf836])))))
        (.node
          (.node
            (.node
              (.leaf 1066 (packHex 0 [
                0x20000000000000002e9ec2,
                0xd5a024d63615eb010e002c2a30300041347a2836c8a7c20]))
              (.leaf 1067 (packHex 0 [
                0x9000000000029162d9c0994476fb48,
                0xdab9a0521a340047e084a100000000000007265652e747c4,
                0x66f4738cdd61f8243018bf7121c00000000000000acc0ef2,
                0xdca126d786b0afc1d81920088551c32a7a62f48312e5e7a2,
                0x1d008c001778182801b91ec19288538ef51003000040a142,
                0x800f9015e1242cfc87c700005908140039469fdc4cac8892,
                0x48208000196db438bd6961d7c08900282a46a416ec2db5d6])))
            (.node
              (.leaf 1068 (packHex 0 [
                0x462adbbf3016a42a57c5604c036c00c6107060,
                0x2ab85321d38f3f723400005818500111835fda7137c6234]))
              (.leaf 1069 0x20002b035c2e37912584c)))
          (.node
            (.node
              (.leaf 1070 (packHex 0 [
                0x30000000000049087d6ae536aa60f444c,
                0xd8e31e42ce438454ca046fd85bd7144af249e8a401fc004f,
                0xbc602000fe808f5eab00c3d00103000dd2b30f8713329926]))
              (.leaf 1071 (packHex 0 [
                0x400000000000071f0,
                0xf1f6376ab22f26290f7513e19001538f0906cda31b02d0af,
                0xd360c2e80840590011958e080028ad4fa4c0cb91ea700003,
                0xa44040015d903d396d7985a84084000d1b0bcb819590215a])))
            (.node
              (.leaf 1072 (packHex 0 [
                0x200000,
                0x6ecd95f17908c0587ae1a00551ae26282aea64a020,
                0x4ba744a6569e0f1b40002962020008b78109e769f60b2e]))
              (.leaf 1073 (packHex 0 [
                0x400000,
                0x49093f6c78d693853e539806f19c23f826e37ca040,
                0x14cebd5b2e627091b800027620400170e5d95f58c157462]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 1074 (packHex 0 [
                0x300000000000bc1edba6d482bb7b107d2,
                0x46b520831a4428d84a04255dda56c115891f7d6c021c0059,
                0x246020013ca3dc20477eba6241030004b480b5f67aa48e6a]))
              (.leaf 1075 (packHex 0 [
                0x100609,
                0x84c890a1bfbd5c4006400087e281001a98f16b545623aeda])))
            (.node
              (.leaf 1076 (packHex 0 [
                0x100000000000002,
                0x778dd2c12640cecd334d46e19c1b300f5dc9018261fc42ec,
                0xee8f10ed1780388008348c14033d1d0de5eee99cc2280002,
                0x3040a0012eeffa87a7cb5324c08901659d647e05283fa3b6]))
              (.leaf 1077 (packHex 0 [
                0x600000,
                0x4dfec38c5505e883ea36905e048c013e007080,
                0x147de00e7c0bf07c3140000701880005abb3b3d03603c4ce]))))
          (.node
            (.node
              (.leaf 1078 (packHex 0 [
                0x800,
                0x451e2fd8fc65deb5c222523b33230373c4f82e8a,
                0xe000000000000f886b0adbd685f179623a37a1dc217015b,
                0x111218000000000000003853c54e82cc74883e8a94190143,
                0x5eaf1c2aa5184b2978bd80aded50061000cea18200090e,
                0x346e08d94779e60000e18810015d7358931fc2b285980000,
                0xf430800bb928f6cfb357b660c108001008e726b7c4d85dbe]))
              (.leaf 1079 (packHex 0 [
                0x200000,
                0x6e554a10b3363065e114490a80a4804d5208020,
                0x274e8321be396d5a2c0000de1820003d4a5d8ec6e5246da])))
            (.node
              (.leaf 1080 (packHex 0 [
                0x50000000000063f16b,
                0xd03bc2ccf890bb89e231c6291c309854a080000000000000,
                0x44a8c5dc803393d9ccb5660f00ce0046d4900c0344a2046,
                0x17ce87d0df80200003398a0800263c79fb5fe55c83e00001,
                0x2c30400088834f461c1a3e4e40850002abe5d14885a8174a]))
              (.leaf 1081 0x2400e81656899dd78))))
        (.node
          (.node
            (.node
              (.leaf 1082 (packHex 0 [
                0x201f17,
                0x221c032e02541e400b4001698303000245d28da402a4f6b0]))
              (.leaf 1083 (packHex 0 [
                0x380000,
                0xe694a3807bab9d083304c42068db13941669545060,
                0x239db768aa919cc91565a330aa0a7c04fde4,
                0x80a308f55bcf4d8a4f2479c0840598011ca0e1000c1b842f,
                0x272c2c720980180001fb0a1001136f9df44a9a05e3280001,
                0xc030800084133e92bad58dcc410700057ef1dce498b232fa])))
            (.node
              (.leaf 1084 0x100020ec85ce1cdf968d8)
              (.leaf 1085 (packHex 0 [
                0x180000000000004,
                0x53188b745632b05672eee8e1e42228167f592253bd981407,
                0x2a4b01f1730043000aea8c1c001098aab205945f45400002,
                0xa440e000590556d7cbe489b4408d0002ffca584ad088b0b8]))))
          (.node
            (.node
              (.leaf 1086 (packHex 0 [
                0x6000000000000568d2,
                0x164eb306593146d5255136182414035890a0000000000000,
                0x393cb0458366b1d05d00660d80b40038948e1015587c22a,
                0x402d5be96802a0004ff8c0c004cda54198a8dedafc80003,
                0x884060099d62ca82777020544106000291815d93d0f165de]))
              (.leaf 1087 (packHex 0 [
                0xc000000000015375100354dd127ce0e1ee32a3704,
                0xe905a20c141400000000000003b0a63e34b901ac0fbee07c,
                0x24821c00de902021ba26010177aefbfec52007400112c181,
                0x802ebb237234b02e35670000a9880c003b4f44235913dc1f,
                0x58206000cedb33499233a12e8086000296aec2fc77e86a96])))
            (.node
              (.leaf 1088 (packHex 0 [
                0xb0000000000407e,
                0x2d582d89463390210473711b627102ca444a140000000000,
                0xcd65df051df42f531e90b9961e021c8161841224000000,
                0x1ec37d56f94aa71952f6fbc2101d400aef7204000,
                0xcd28e656fa64afc1a5dd824019400569838,
                0x7137ac7f02107d54a9d6800ae00156e306001fe018f41401,
                0xddb4be004a00054c28600552ba07793c26614ac0000a7103,
                0x324149238fca89b62e00001486180032b2d31d2df82686,
                0xf020c001bdc23461a765b57f408b00041f3ce3e8cd342778]))
              (.leaf 1089 0))))))

/-- Kernel-checked Algorithm 1 certificate for `1026 ≤ b ≤ 1089`. -/
theorem certChunk_016_ok : ∃ node : CertNode, verifyNode node 1026 1089 = true :=
  ⟨certChunk_016, by decide⟩

private def certChunk_017 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 1090 (packHex 0 [
                0xa00000000000027e8b,
                0xf31be0dec507f1d39f30f010e80b0f989100000000000000,
                0x44f52188fd851efdb667e0900650015ab0e18001d88044,
                0x3a050fb15480128001538a1800c1fb6e5a01741befd00000,
                0xa430c000abe9741e8e2db62b008b000505e91c5a76df0ba8]))
              (.leaf 1091 (packHex 0 [
                0x6000000000007bcd4c,
                0x1d87eecbac0877f99db1b8275c2d33bca0a0000000000000,
                0x1c9db6f06e5e59cb525c30612410e806f8e101025c50d860,
                0x47fb6e88ad003a00089a0c0c00eb787b4f2a5dfdc9500005,
                0x4c406001da66d1c5295b88d80106000238ad4b73559a4d52])))
            (.node
              (.leaf 1092 (packHex 0 [
                0x6000000000006f8908,
                0xa552c4edc699d0a2ab1361834141aec90a0000000000000,
                0x15961b85a7c86e6800801b20dc0b48038ca0e1010f933879,
                0x30db9ab60d002a0005030c0c007f611da65005e86ca00003,
                0x8840600101591fe1a107362641060005b3eb4b20cf9216ca]))
              (.leaf 1093 (packHex 0 [
                0xc00000,
                0x227d6d927ce1256431a7eb7b0f211240b515890e0,
                0x65970a257214a8fd5c00015220d0003cfe120cd236ea01a]))))
          (.node
            (.node
              (.leaf 1094 (packHex 0 [
                0x8000000000000008c628d847,
                0x3a5ad52b26d684403d20179444010003bcddf7c2c52bfe52]))
              (.leaf 1095 (packHex 0 [
                0x700,
                0x897839f6d3bdcc353dc33cacb1b8276c2d51cca,
                0xc000000000000017dbec27c61ea3111a3c55e15815180a1,
                0x359015bf35e238353ea04a836805a0011eb8c1002686642e,
                0x6dc5d84bbf80180001fd8a100107240de878f5dae7400001,
                0xc430800181fe9a5e3569ff78c10700035d8826034c447e2e])))
            (.node
              (.leaf 1096 (packHex 0 [
                0x60000000001019fc5f9f5e231890b37ec,
                0x618522435744b4284a09fb23f25686a8dfd4901002380060,
                0xa860600271153d7e0df6ad84c10600091bb42f0ae5e7ed36]))
              (.leaf 1097 (packHex 0 [
                0x100000000000000038ed32a3e,
                0x76892a5b18382d022c00930e38200ba6ffd10d55191edda])))))
        (.node
          (.node
            (.node
              (.leaf 1098 (packHex 0 [
                0x30000000000000037f073d48a7804267a,
                0x41bb078067c023e807040070f9b8f6b7f0844a78008c0009,
                0x48504000d81f0cc0dff9b72cc103000bff6adf0b48fc0dea]))
              (.leaf 1099 (packHex 0 [
                0x101058,
                0xf06007f71828438009c0011e42810002f43b060fb927ed9a])))
            (.node
              (.leaf 1100 (packHex 0 [
                0x800,
                0xdbe2f4405d57467947b2266e3236380851685ca,
                0xe0000000000013874fc49273ad8261708a6221e021d8162,
                0x2692180000000000000024660686b084088a79ed1c198147,
                0x604a1c287cf8387bbb4b86113310062000d17182000b0e,
                0x35507c3d8a42a10000e38810014d002bd19ca55ba0480000,
                0xf430800111593b2ec5c33c3d410800042fbee33aca1d1bd6]))
              (.leaf 1101 (packHex 0 [
                0x600000,
                0x13de14869046eb10ff647f05e04980143e47080,
                0x1a6af465a138c42904000070188000573bfd6db09b50ffe]))))
          (.node
            (.node
              (.leaf 1102 (packHex 0 [
                0x2c02a02d7fdace4a8e61e04c036400c3407020,
                0x6937818203a34b6c4000058182000487696fe3da92e84e]))
              (.leaf 1103 (packHex 0 [
                0x101c64,
                0xd087d66ed0cb6be00a80014583010004cc8dd17eb560fb86])))
            (.node
              (.leaf 1104 (packHex 0 [
                0x80000000000000,
                0x80f8a28d8cbdfda5512d5612c1178075e6100c0b5268ea6,
                0x219236ea7f00288004b90c08002c0bec931e38c265800001,
                0x803040067c7bf9aae359640ec0840002767cd84dcaa23cec]))
              (.leaf 1105 (packHex 0 [
                0x400000,
                0x1f2b0726e0d62ecff92ed745113c18b414cf089040,
                0x44494d5f688fd7a6ac0001cc20400033a482d771a6814a8]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 1106 (packHex 0 [
                0x5000000000009500f7,
                0xd16e9efbff39cbcb48d1b627302cdbb8a080000000000000,
                0x4df787b3579a1edaa7392e0e80c60042628e0c01f3c62cb,
                0x57b4585065001f0003118a0c034c4ae3cddb80c8fbf80001,
                0x2030400079a99495c03d1f2fc0850002979faf3a7aaf8a46]))
              (.leaf 1107 (packHex 0 [
                0x5387e93311f951d0e25b402d400909c6020,
                0x993b096c426da3cfc00004a18200049c6c1846bb33fcc2])))
            (.node
              (.leaf 1108 (packHex 0 [
                0x1000000000007d54ea0cc59f5,
                0xcbe8f784bb74901186c20632a502000605fc7e8ea24099fc]))
              (.leaf 1109 0x4001a239e2300f803c132)))
          (.node
            (.node
              (.leaf 1110 (packHex 0 [
                0x50000000000000ee2e,
                0xa4872d7380d1fcfa4e50e20f7c098d288080000000000000,
                0x54b5e7956ae5d65604fba08805e0013418e0c00419bbd1,
                0x4ef3bdd60500118001368a0c0008884647ea110f5ea80000,
                0x9c30600024eaeea3d6f998d9c0850002043d83e81f3a113a]))
              (.leaf 1111 (packHex 0 [
                0x900000000003f5da6156ebf5f4b378,
                0x4822eab22635b44bdb10a10000000000000b7d9dcb903ba9,
                0x6a310fe9182204253819f14921c00000000000001c2fa942,
                0x1b53d2ddd558f9c1e019c008df41c31da4befbacebfb0985,
                0x28008f001846182804141cd8d117cf0127d0031000426142,
                0x8010234da04f546f836c00005a8814004d959eefae14aef8,
                0xc020a000a1ac90c0d8118c7b40890003bfee56f5b7f8c9ec])))
            (.node
              (.leaf 1112 (packHex 0 [
                0x500000000000019be0,
                0xd76afdf1e4ae62b74310813600ddef49080000000000000,
                0x10ad54cb633473b9b47e4609c0708019f40e0c005555aa6,
                0x14d45c6f3b80148001848a0c0033f0aec83aabdda0080000,
                0xb430600049da12fe32bbe37b8085000593f0c35e06c734c6]))
              (.leaf 1113 (packHex 0 [
                0x30000000000003d4a753671f50e02838c,
                0x502110412e80d518490401e763e696b90fe1e558011c001e,
                0x70502001d20dde1e53f7f42dc1030004aa3ca5265fad4096])))))
        (.node
          (.node
            (.node
              (.leaf 1114 0x1000c05dfb246c19da666)
              (.leaf 1115 (packHex 0 [
                0x30000000000f2e64e46b64733e4cf58ad,
                0x7f5f2463a14566ec0a044ecf0e1ba90af51f38d402580069,
                0xe460200068e83aedee6f367981030106c3ccc4e1a3f2f354])))
            (.node
              (.leaf 1116 (packHex 0 [
                0x6000000000039ac066bd1756b56904746,
                0xf0832483a885791cca09a15cc50dfe56626eb2fc025c006a,
                0xd060600110aec52fc637841fc10600355be73dfaacd29a7c]))
              (.leaf 1117 0x3001713603e6eadb45844)))
          (.node
            (.node
              (.leaf 1118 (packHex 0 [
                0x50000000000051c3d0,
                0x1fdd54e4f2ca0b8c26d18020a0210cf09080000000000000,
                0x4248ecba8c8c16fc6b5cf60d40ab0033f90e0c01181e2f7,
                0xf12ac1594c801c00028d8a08000ad98e88bb9b73a4b00001,
                0x3040004ba97bda8a6755ffc08500074e01fc04ab902cdc]))
              (.leaf 1119 (packHex 0 [
                0x200000,
                0x12b046e8e80982908f036b066051c0181287020,
                0x3401ff63844638fee400007a1820003b2d14b056859ec8c])))
            (.node
              (.leaf 1120 (packHex 0 [
                0x60000000000000039f66a12173bfdcad4,
                0x3d0d07c06bc0262ec808005b7788441c0ae85bdc008c0009,
                0xac5080012cc67648dcc89d18c1070002c67cd23820710aa2]))
              (.leaf 1121 (packHex 0 [
                0xdd6c16df,
                0x27897129b6f3023018600517c381000956c73b7f54eeaf16])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 1122 (packHex 0 [
                0xa00000000033a235eb3687433d7c3e,
                0x7e6ac23294457c748b08a120000000000097dfb6c3575360,
                0x3a44db3bb8229034282d8cd12200000000000000a3f02b6a,
                0xdeb01d1e63a272c288273011cd92038000000000000001df,
                0x86577992ac5f10e5df82801d6006f543860491bc4e510d80,
                0x14e00600b00015c0305003470673cfc69e8975e000220102,
                0x801464c84d45d0e18253000035061400243829e38b0f87ef,
                0x5820a00085299c325acda9b2408a0437387a416c1f118c34]))
              (.leaf 1123 (packHex 0 [
                0x8000000000000015804a7a11,
                0x1018440f531484503e40184ae401000578d38fe316c4dac8])))
            (.node
              (.leaf 1124 (packHex 0 [
                0x204681,
                0xa4ec0abd203498a00a800140830300243aba811cf2a6167c]))
              (.leaf 1125 (packHex 0 [
                0x301812,
                0xf95fe87625e833a009e0012523040002125fe38a73a1f2f4]))))
          (.node
            (.node
              (.leaf 1126 (packHex 0 [
                0x600000000000000169c1798ca08c5,
                0x190de56a0d80b180373a0e080064a0aafa931e853f400007,
                0xc84040006cd9d21ae6e6eb8441030004abe6ffa34b97b708]))
              (.leaf 1127 (packHex 0 [
                0x4000000000009d9bbace930cc3bf557fa,
                0xeae31cc29e4322188a06000000000000000b8087b4ea5b90,
                0x94ebd89e0ac08300216f0e080077fa661822da9adf080005,
                0x904040051066fde40dadfb918084000416a711c7263eab96])))
            (.node
              (.leaf 1128 (packHex 0 [
                0x500000000000040e23,
                0x89f30f1a18ab1027e930fe12300c7b849080000000000000,
                0x42cd98e49184acf781b7609406b0017d78e0c008f3263e,
                0x23c1d92ce2001380016c0a0c007d60c954eab90a58100000,
                0xac30600343beca280f48a21fc08500037b916453c49cea30]))
              (.leaf 1129 (packHex 0 [
                0x800000000000b59b762ce40653b3904ad,
                0x20831d22aa0339a98a0c0000000000000006790fd70cfb7b,
                0x9c3979960b008500222a8e1004980d8080149a4499300005,
                0xa4408000a03578858d033598408800033a84959140f4a8ce])))))
        (.node
          (.node
            (.node
              (.leaf 1130 (packHex 0 [
                0x60000000000001e083613d736c5065923,
                0x1b8f0c80d18073920808012f3ce1f32c17a044fc00dc0014,
                0x38506000a96f595e27dffa8ec1070020bbcde86a3675d9a6]))
              (.leaf 1131 (packHex 0 [
                0x3000000000000047de3a1efbee57169de,
                0x61c50c40cd006f64480402b012076f6d402fc3ac00dc0013,
                0xbc50400279d48bdbd065768441030002139febae31716764])))
            (.node
              (.leaf 1132 (packHex 0 [
                0x100000000000000792c56e3e5,
                0xeaad834fe84584e049a02019a4020003b18887204ec01412]))
              (.leaf 1133 (packHex 0 [
                0x9000000000000245d85697d2ab11992cd,
                0x34af0e40fa809bc3890c01c05c593c3e6994ab0c00f80018,
                0xac50a0015c6e1eceee14e7df410a0003169386da824d0c2a]))))
          (.node
            (.node
              (.leaf 1134 (packHex 0 [
                0x200000,
                0x7bb999e42fdcdd44d9e5ad90cc0d84079ee88020,
                0x416505960eef31773c000116202000273ae47d03f1a1d6e]))
              (.leaf 1135 (packHex 0 [
                0x1072bd,
                0x3106fb3aeb1d05200e400217c30100044c01ea8ee7655c7c])))
            (.node
              (.leaf 1136 (packHex 0 [
                0x200000,
                0x57dc2e5c577d40eeaae2b05e04940141647020,
                0x15c7f04f673f294c40000701820003e63aefa4c2ebf666]))
              (.leaf 1137 (packHex 0 [
                0x1004e1,
                0xdbbbedcfa0f142c0082000d3228100020ef08ec894ca0d48]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 1138 (packHex 0 [
                0x20035e,
                0x222cbe0876999e4006a0009802830010fbac4def6c5b4862]))
              (.leaf 1139 (packHex 0 [
                0x800,
                0x5750f43e7312fa15674d59ebf16a1e001cc1e49,
                0xe00000000000000eb8a97b9f83d9e536725ce144139008e,
                0x61101800000000000000058c2fade51ee4433bdc6c1200cc,
                0x2c0e1c282ebdc0044288640acc700420006d11420010bc,
                0x41a32d05e663e700008688100077642997b2e1e79aa80000,
                0xa43080018d990c0c5b6045d780880006b23074769065162c])))
            (.node
              (.leaf 1140 (packHex 0 [
                0x50000000000001ea7b,
                0xde4a39645713af34edb10412c80d2cd89080000000000000,
                0x378e27297cad9ba7a604a09806e0018e30e0c004b41664,
                0xdb76b5b52280140001780a0c0030319aacb837916c780000,
                0xb03060008b88f6fb8a55ef71c08500024e65f74a1c239aae]))
              (.leaf 1141 0x20077c7e2020bb35b1bb0)))
          (.node
            (.node
              (.leaf 1142 (packHex 0 [
                0x200000,
                0x8190f436e82f0d26d9c44af10a13840e09309020,
                0x409e767e055b86151c0001782020002bd5c211daa55b5f6]))
              (.leaf 1143 (packHex 0 [
                0x5114b35779628817acbac0260006c,
                0x1460200050683b57b81ff8dd01020003130109f222be8810])))
            (.node
              (.leaf 1144 (packHex 0 [
                0x3000000000000144666379a53625aeb44,
                0x96bf0ec107c0a9a80904012ea195b23058dbb1cc0104001a,
                0x1c504005cc0fdc5aaf74704cc103001899f0417dc3a38e1e]))
              (.leaf 1145 (packHex 0 [
                0x6000000000011782f460ed5d7728b91bc,
                0x19c31ee2e443b2898a0852b6eaf8b5462174eefc02040052,
                0x206060154f6acdbf6009fdb24106000fe7ad45e32f665cca])))))
        (.node
          (.node
            (.node
              (.leaf 1146 (packHex 0 [
                0x30000000000061f032314ddd1c28b5bb1,
                0x1abf20230f8410c00a043afd0679c1a7a3c4c16002180057,
                0x7c602000c31c8d1d50421ee6c10300034480f4973c2731ce]))
              (.leaf 1147 (packHex 0 [
                0x200000,
                0x12a877ed012f1c0a519b9c4db720831d042e9b4a020,
                0x12b02f9a92d5cab684000336202000278a3c5777b545c68])))
            (.node
              (.leaf 1148 (packHex 0 [
                0x600000000000001b0b643f624d95a1047,
                0xf5708c07ec032104808009f0929064dcdefd024009c000b,
                0x9050800058ab111b09d34a3a41070003641694024a6d7916]))
              (.leaf 1149 (packHex 0 [
                0x4911ed11212fbb2f4fde402d0008ef86020,
                0x16117071f1908f058400004a18200054a42aa7cfa1a5aa2]))))
          (.node
            (.node
              (.leaf 1150 (packHex 0 [
                0x200000,
                0x23a9d233dc590e1cd01924a512015b410c0fc9020,
                0x5bf83975498661c64c00019a2020006cd062c6b422c8d82]))
              (.leaf 1151 (packHex 0 [
                0x1000ce,
                0x8de149de766851400520006242810002ace99477d5400358])))
            (.node
              (.leaf 1152 (packHex 0 [
                0xc0000000000003ae04,
                0xfaa2381391a8c433e750fe12400c8d589140000000000000,
                0x22a70481d0853262298eb60b808e80264b0e200a1ec8732,
                0x8b67f80dba80228003a68a1c00ef292973bafd4b03380002,
                0xc840e0036c3b81a54fa640b9c10d00071bd51bf028af800e]))
              (.leaf 1153 0x100027c635ae284888e0e))))))

/-- Kernel-checked Algorithm 1 certificate for `1090 ≤ b ≤ 1153`. -/
theorem certChunk_017_ok : ∃ node : CertNode, verifyNode node 1090 1153 = true :=
  ⟨certChunk_017, by decide⟩

private def certChunk_018 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 1154 (packHex 0 [
                0xc000000000193452c73feb4e6034f1562b5623985,
                0x3e86490014140000000000000a0e5aead499975e141d3c4c,
                0x26023a00f36f20222d78319e29489c58506007900126a181,
                0x802306e8628cd5a803380000b2080c002af189cd9345d9b7,
                0x982060006d975d0cfefed5b5c086000346e915e9cd40ffea]))
              (.leaf 1155 (packHex 0 [
                0xb00000000002b62,
                0xb56b7b52c61572282d3eaf1c82978315080a140000000000,
                0x590aea9eb42e33307da0d4be61f423a8182a69224000000,
                0x1650f08b51af26f62861dbc2201ea00bd78204000,
                0xfaee5d06ba425c196c9182501a6005cd838,
                0x707543de1c97af88bf0e600b40016be30600a04ba45363c5,
                0x29a1fe004e00059228600642d6c5634fce0b7b20000ae103,
                0x7c926d194f323fbf3000015061800363d47de70f78486,
                0xb820c0039580aa82546b1018c08b0030b8b600029a84455a])))
            (.node
              (.leaf 1156 0)
              (.leaf 1157 (packHex 0 [
                0xa00000000000023c7f,
                0x403c45c13fade59d5690fa11d80c18c49100000000000000,
                0x6b227966b111a589fbf1e09406980173b0e18021ebc7b9,
                0x1aff48591980138001648a180027a27c2da48a765fb00000,
                0xa830c002d208cfce88c18e6e808b00029dd33f89b2860746]))))
          (.node
            (.node
              (.leaf 1158 (packHex 0 [
                0x600000000000fc8c32,
                0xef07d605c5e418932071ce2a08326d2ca0a0000000000000,
                0x47c0ed380adeaff366bd8c613011d8079ff90104b58e7618,
                0xfda3d72efa803c8009390c0c007f1fcafc28aadae2d80005,
                0x94406000a3607382eadda2d3c106000306095630bd7cf140]))
              (.leaf 1159 (packHex 0 [
                0x80000000000000026514dbe2,
                0xbe374c9ed7b9831027400b42038100026a1f05e8ec1c8ecc])))
            (.node
              (.leaf 1160 (packHex 0 [
                0xc0000000000006a9ab,
                0x5e152bd5fcae84f29910fe12500c9ff09140000000000000,
                0x16f3788b751918a8a3d37e0b808e8026788e200dd1cf5bc,
                0xf006fab04c80228003a98a20010f2cf9affd172487380002,
                0xc840c00001d50d8bcb4614b0410d000297a59e7c3214905c]))
              (.leaf 1161 (packHex 0 [
                0x10a439,
                0x8320e25c2a9064c010000289e3010002d09384aeddc549aa])))))
        (.node
          (.node
            (.node
              (.leaf 1162 (packHex 0 [
                0x200000,
                0x517dba572ceaef359c34305c04700131e07020,
                0x1ff99234aa1aa5d0400006c1820002aeb261e712d2ac84]))
              (.leaf 1163 (packHex 0 [
                0x200000,
                0x9e1ccedbfac16f57d724eae71241638116e0c9020,
                0x6228c7af079c7232cc0001a22020004ca51842d890d301a])))
            (.node
              (.leaf 1164 (packHex 0 [
                0x60000000000000091181787a530400394,
                0xf3eb08c07fc032a4c808004881b59452bc9a096800a0000b,
                0xa45080020edca9bf50193c62410700029cf58e51b045da58]))
              (.leaf 1165 (packHex 0 [
                0x3000000000000f73baaac02e5,
                0xb5718b524e4c8bb0fa20f64c8486000228a2a9b651ea30a4]))))
          (.node
            (.node
              (.leaf 1166 (packHex 0 [
                0x200000,
                0x29bfb87d9588d110d66a2ba30f211280b52f89020,
                0xe0cb00065f8b23c1c0001522020008c9d3bfb191dae304]))
              (.leaf 1167 (packHex 0 [
                0x300000000000002eb0cdf3bfc2ed59c53,
                0x390b0c60ce40708288040014cf8b11ce5d57fa1400dc0013,
                0xd45020006e9fe5eabb29e362c1030009bfd28bbbb8f25ff4])))
            (.node
              (.leaf 1168 (packHex 0 [
                0x300000000000810567382126c651409f8,
                0x31f1ae26282ae7c89040ae2d775d62d3ddbca2401c40042,
                0x38602000891db537bf913ae0c10300093e55aea650ad1930]))
              (.leaf 1169 (packHex 0 [
                0xb048f19a,
                0x504caac65161024019400564838100398c13a2a8c50743a0]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 1170 (packHex 0 [
                0x500000000003e1db23,
                0xf2c8d0c260aec8287bb20a3218438da4a080000000000000,
                0x87d6d00adbfe2a89bd6b7210c0f1005bf0900c03b8d4db8,
                0x710b16866e80240003e90a08005cb497de1abcd23db00001,
                0x543040019e2d790551eb5c45c0850004082e9aaa926603ce]))
              (.leaf 1171 (packHex 0 [
                0x1000d0,
                0xbd4492d31cd4996004e0005aa281000391f376d415715634])))
            (.node
              (.leaf 1172 (packHex 0 [
                0x400000,
                0x105f995ed4e1ae4b4540b04e037c00cbbc7060,
                0x7f4de67183b7caef40000581850017cd70fc918717788e]))
              (.leaf 1173 (packHex 0 [
                0x8000000000000ca388630b910b3c625bcb8,
                0x431701ea01dc2e890e00000000000001249438019033926e,
                0xf6e23a14813f0092a1101b92597c63c6f5a05710481280cf,
                0x2d261c2807f9099ec4c5952a83500430006f3142001432,
                0xb8127713169506000088881400b9d51ff86d029ec0f80000,
                0xa83080051cdc4800c57cbc0fc0880006a93557ba61068c46]))))
          (.node
            (.node
              (.leaf 1174 0x58e93c7e754925824)
              (.leaf 1175 (packHex 0 [
                0x300000000000003a5a315268ef925f073,
                0x9b070d40e3c084f1880400226704a598bf2aa5a800e80016,
                0x285020016df90f6f63aaf5124103000407ddbb5951c7b086])))
            (.node
              (.leaf 1176 (packHex 0 [
                0x5000000000008a1892,
                0x6a9eb95a6565efd16a31a424fc28bef89080000000000000,
                0x3fbe51f53e6d55d397c9ba0e00bd003d580e0c058e99815,
                0x7affcee3e5801e0002e28a08004a404f588df96786e00001,
                0x14304000d759ee35fe8b142f40850008d1f376f6d27bcb46]))
              (.leaf 1177 (packHex 0 [
                0x8000000000008846cfa19f68,
                0x150e037868618ab0dce0c85d448100085c8acf620ae749e0])))))
        (.node
          (.node
            (.node
              (.leaf 1178 (packHex 0 [
                0x400000000000a655aecaa335154dd0edb,
                0x3aaf1e02c50371148a06000000000000000bf37e9a38d3f2,
                0x61f533160b40888023cf0e08009b60df075c8f6c36100005,
                0xd040400102a2965583212a33808400068d89242e46195924]))
              (.leaf 1179 (packHex 0 [
                0x80000000000000,
                0xa73d6341c051510c59f386216416480b083100c57f2f0916,
                0x1eccffb96780308006600c08000c21cd4384c41f23580001,
                0xd4304000031bc38a5d0bf9ec008400039431332ff1e9c786])))
            (.node
              (.leaf 1180 (packHex 0 [
                0x3000000000005fc45f5a83fdb7cd3d427,
                0x14bf198237c2605649040eaac18d81c40917f23401b0003d,
                0x10602000172413933a7ce686810300034522d5d06cc79a8a]))
              (.leaf 1181 0x40003941b775a27643042)))
          (.node
            (.node
              (.leaf 1182 (packHex 0 [
                0x200000,
                0x769c0da406aa3139d702d06004c80159647020,
                0x14b0e25e29d51b5ce8000074182000c66b776439ce1e4c6]))
              (.leaf 1183 (packHex 0 [
                0x200000,
                0x8bfd581f7860f0dccadc3309808f403d57c8020,
                0x2777b26401c146ce00000c41820002a86ce304325db13c])))
            (.node
              (.leaf 1184 (packHex 0 [
                0x400000,
                0x21cdadea7d94e67dc5758506204c8015a3c7060,
                0x1fe47f0d21e4c0c2c800007418500182ec9700c59e0ce72]))
              (.leaf 1185 (packHex 0 [
                0x200000,
                0x701b4acdde51fd5d78d0106e05a801c85c7020,
                0x221d5532016a9d1a4400008618200463261e9c37aca9f3a])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 1186 (packHex 0 [
                0x3000000000011850931fd7001cd175499d27f29,
                0xa4634769118a050c0a4c5272cc7aa2875c02a800824c6020,
                0xe09efa1fc656ee9dc00004618300a2f1f4ec6d4498786a]))
              (.leaf 1187 (packHex 0 [
                0x10068d,
                0x687c592e940f3f6004a0005222810002a3a0f4d091446e06])))
            (.node
              (.leaf 1188 (packHex 0 [
                0x40000000000039e368032f275c78c5b19,
                0xa73f1aa259c29e848906000000000000000d8cb0d93d933a,
                0x46295f8a0a4079001d2a8e080028681c4f42dcb803a00005,
                0x104040005d429458e0879982c084000893525e7c841653f2]))
              (.leaf 1189 0x4000890acef5a63c0550e)))
          (.node
            (.node
              (.leaf 1190 (packHex 0 [
                0x12000000000001d3d3299da0181,
                0x8bc437456aa2a836b03144612200000000000001253beb9b,
                0x37f94fd5171a39c2a028d01311620380000000000000024d,
                0x35e4b0d91878d2fe8c82901e600761238603648e6e26c351,
                0x3cc66000b60016d830500010947b0903aab7b78000235102,
                0x800e209fee1955b87cec00003686140075ec7bbb5d429a53,
                0xa020a001df67070b54883ff200890004eb5f8d5d080b1f26]))
              (.leaf 1191 (packHex 0 [
                0x5000000000000bbc43,
                0xc62c7519bfeee5d9977138186c1469189080000000000000,
                0xb62954c18aac1891b3b5a0b00878023450e0c00b7ff92d,
                0x5d53257d8180178001e78a0c0012b270ca32dd60fb300000,
                0xd03060017350813f03ef23afc08500074657cf979f6a3766])))
            (.node
              (.leaf 1192 (packHex 0 [
                0x200a20,
                0x73fa8962029e5280072000a8028300022943d899b7276e42]))
              (.leaf 1193 (packHex 0 [
                0x100000000000010bcc09a6f32,
                0x3fb02bca8758882097c06b332482003ff2a53c7211029c92])))))
        (.node
          (.node
            (.node
              (.leaf 1194 (packHex 0 [
                0x20,
                0x295e7c1514fec2aa0800043620100058488a2949981809c]))
              (.leaf 1195 (packHex 0 [
                0x200000,
                0x203bb16a964412099df56b2cf1a8255c296e109020,
                0x121cb46b5a1ac455940002842020002879d3203bcc40302])))
            (.node
              (.leaf 1196 (packHex 0 [
                0x380000,
                0xecedd695b7f57f67d988f61648fa177a1e52365060,
                0x712f3527646f5a2be73ab3f0be0c3c0673ec,
                0x80a7e5723513a56df22dcec0900660015f88e1001a72b65a,
                0xc3e1f816d5001a8002568a10005213950f7929725de80001,
                0xfc308001f215996dbc361aebc107000357937cc4d109cac6]))
              (.leaf 1197 (packHex 0 [
                0x90000000000073d92fa544e8ce5dda035,
                0xde411c6290c307cc8a0c287c6a31ca57fa88f72401dc0047,
                0xc060a007f83444470525f64dc10900025966203f0d49df54]))))
          (.node
            (.node
              (.leaf 1198 0x117a93f1a5ab1e416a)
              (.leaf 1199 (packHex 0 [
                0x200000,
                0xcc11d5324c0e1ee0ca3789f0e00f440955d08020,
                0x38859d37ae7f851ac000132202000246ea9e80a4a26dc8])))
            (.node
              (.leaf 1200 (packHex 0 [
                0xc00000000001b480257f6c6b5dba0dd25f7be41c6,
                0x4e888b2014140000000000000471ce92855817012b1bd244,
                0x2a8298013a0e2020ca0f1735dbbecd6bcba008800168c181,
                0x8017e937ffe3dec6fe4b0000cf080c00140ed69db7ce0cc9,
                0x4820600251d0309f11da2c53c0860006bd925c41b622c042]))
              (.leaf 1201 0x3b5fe219225929e02)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 1202 (packHex 0 [
                0x80000000000000,
                0x8e6d08fb87668a11bb81e6616816900b489100c1606d2ede,
                0x9605c40838803100067a8c0800602fadf2af3e2688280001,
                0xdc304000412a88b3373e68e48084000401a2f165e2ffbcf2]))
              (.leaf 1203 (packHex 0 [
                0x300000000000009f535bef70e847b3cd7,
                0x4e3d0d20e0c0820b880400dcf6b62ebb2db88e8400e80015,
                0xcc5020004a9833611ebab67741030002d9454751a85a76c0])))
            (.node
              (.leaf 1204 (packHex 0 [
                0x10497a,
                0x1477cdd5820506000ca001b3c301001199afe06e96b42cf6]))
              (.leaf 1205 (packHex 0 [
                0xc00,
                0x346d69270b3d9ee08d6f602cc008d6860a0,
                0x4aa3c12bbbe2d8565c00004a1880008491780f4ab57b72c]))))
          (.node
            (.node
              (.leaf 1206 (packHex 0 [
                0x3000000000000007ce41c6d7326a0c3ad,
                0xe697084074c02badc804004bcf48448d919faa2c0094000a,
                0x8850400074c33865c6cfc40681030006cd3ab00ea63aea20]))
              (.leaf 1207 (packHex 0 [
                0x3000000000000969208aa9ae93c0071cd,
                0x519b142195815b2589040597e2f87c124dface1c01580029,
                0xf46020005873562d3fc611fb0103000c6bce0abf512e6366])))
            (.node
              (.leaf 1208 (packHex 0 [
                0x43fceaa2909acaaa0f58402440064,
                0x1c6020010af213a514ae2bb2c1020002dc57e710e6f281de]))
              (.leaf 1209 (packHex 0 [
                0x200000,
                0xa585a34a0b8843ca7e85707806680232f07020,
                0x16e156830b2e7c9a9c0000941820014f4c29d4166e02412])))))
        (.node
          (.node
            (.node
              (.leaf 1210 (packHex 0 [
                0x200000,
                0x74162030edb995a8687fc86b13217b81370789020,
                0x101b74efdb12e1291c0001b82020002e95525df01468804]))
              (.leaf 1211 (packHex 0 [
                0x800,
                0x2aa653a4d94c7ac24fec2de61f1e22cc4380150a,
                0xe000000000000a98335ececd32c280372bb1a1a01bc00fe,
                0xca9018000000000000002190d1c0e0a8acf15dacec168113,
                0x48721c281a2251398f9951605ec0055000a4c182000846,
                0x26497237af9fbf0000bb0810004596a16fc50cefe3600000,
                0xd430800057307890ac316574408800023a68b0b8ef9c07e4])))
            (.node
              (.leaf 1212 (packHex 0 [
                0x400000,
                0x1b246be9153201cb2179b04e038400cf307060,
                0xfa4bce8e17b5a91f000005a185000d62f08aba55fe4a6e]))
              (.leaf 1213 (packHex 0 [
                0x1000000000000002b33513064,
                0x138ce98cdaec840037e01445838200138e6fa5cf3d495808]))))
          (.node
            (.node
              (.leaf 1214 (packHex 0 [
                0x12a818,
                0x583ccbd5a17fe6a014e003f04301000680e4dd397b5cc13a]))
              (.leaf 1215 (packHex 0 [
                0xe000000000001cc9bbdcb5b1d40910f1dd2a62482c90230,
                0x81121800000000000000a77beb1d2d3418a94ca61c1e019d,
                0x8e631c28881fc7d88d1d8ff6666007700121518200026f,
                0x91f3fb4df6231d000126081000bf13003b53eeb4bc400001,
                0x28308000d61dc1bee549f534410700114d268129d1355082])))
            (.node
              (.leaf 1216 (packHex 0 [
                0x400000,
                0x2fa6c2d48ca9215af8787645fb1d62b1c3499e0a040,
                0xa5bc4d80fcb63743c0002d620400034f083c976b26781c]))
              (.leaf 1217 (packHex 0 [
                0x100000000000000024105f53b,
                0x67d2c061c351831026600ad6e3820011bbce5dd8475fda8c])))))))

/-- Kernel-checked Algorithm 1 certificate for `1154 ≤ b ≤ 1217`. -/
theorem certChunk_018_ok : ∃ node : CertNode, verifyNode node 1154 1217 = true :=
  ⟨certChunk_018, by decide⟩

end Papers.arxiv_2406_06191
