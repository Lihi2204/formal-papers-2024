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
# Algorithm 1 Kernel-Checked Certificate Part 06 (`834 ≤ b ≤ 1025`)

Kernel-verified (`by decide`, zero `native_decide`) Algorithm 1 range-search certificates for
`834 ≤ b ≤ 1025`.
-/

@[expose] public section

namespace Papers.arxiv_2406_06191

private def certChunk_013 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 834 (packHex 0 [
                0x200000,
                0xa137e51f683c921d9fa609dc31e02c6c374a5ca020,
                0xbb923f2281481b1e40003002020002eb34fd638f3b5f36]))
              (.leaf 835 (packHex 0 [
                0x100071,
                0xc97cc6d588d91de004a0005362810002bd9086e27059f07a])))
            (.node
              (.leaf 836 (packHex 0 [
                0x400000000002357ccae2ee408ab293810,
                0x74431aa25a429f4bca060000000000000014c3fe3419fb2b,
                0x3cd1dc0a0a407a001d9f0e080081d43aed8d8e546b180005,
                0x38404000c7bf8a4ed9bf60f800840002559723b279a3f4b2]))
              (.leaf 837 (packHex 0 [
                0x180000000000002,
                0x37920b85fcce1be2fdf48d218c19b00dfec9224b8befebaf,
                0xbaf3239dcc80368007bb0c20007fa9a88543cf925b380002,
                0x20410003d4206fc6c219e14bc08e0002da0ad9ddc56ed1c2]))))
          (.node
            (.node
              (.leaf 838 (packHex 0 [
                0x10007f,
                0x4fb524c5e95895a004e000592281000269ad7066a24a453a]))
              (.leaf 839 (packHex 0 [
                0xc000000000001c09203b5491ef5bb2471ed562cc3,
                0xb203817a941400000000000000d119462ab46e5185d3af84,
                0x1f01ac0096fd20207790d70859b974bf8f70061000cb3181,
                0x801d04c668f0f650a33c000088880c0026ae8d1d640c778d,
                0x282060002bca6fb1d671385f40860005c3dcf79ecf2b73ee])))
            (.node
              (.leaf 840 (packHex 0 [
                0x300000,
                0x2bbae3b9f612fdab8b285daabfc0f14521fa3825ec5,
                0x8b000000000004303d5d2b90aa2a51057a308716c1e2c1d0,
                0x370a1400000000000018d79aaccd8da74dc837e35e1981ac,
                0x80efdf922400000000000000ca35ee390b59cf0651f2bc1c,
                0x817c007bf32044a5e27c7f012dc47a6a1020015000400c38,
                0x7013ab6192f0eddc5a706009600108c3060027c0b72364f3,
                0x7a44880042000446287011b3389938a0741676a00008d103,
                0x7331499fb0d0d87f600001206180101bc804d34e09d96,
                0x8020c00384a6adde913a6708c08c0017cb196be8ceb559ca]))
              (.leaf 841 0))))
        (.node
          (.node
            (.node
              (.leaf 842 (packHex 0 [
                0xa0,
                0xc889da6095841dc3fc445670cc0d68078208,
                0x910c193661bcf4e024de3140800548010078e1800293ade4,
                0xa512bbec3980108001118a18001a8f660baf82d878180000,
                0x9030c001d7a8b668a2581707408b000275c91a7be04ba2e2]))
              (.leaf 843 (packHex 0 [
                0x6000000000001f9339,
                0x59e38f781da5d9946a31681da01c2858a0a0000000000000,
                0x8db37e4767d4fedfcd5d5e0f80d6804bbc10102201c82f8,
                0x8e5e1ded2d803080065d8c0c0035d693a5feca40e9580004,
                0x44406004919bc8e668256d524106000214c66b6c59b1a2d4])))
            (.node
              (.leaf 844 0x100078055faf616829836)
              (.leaf 845 (packHex 0 [
                0xc00000,
                0x85dba859d67c5a2818a033d0c60ce8070da49100,
                0x92fd8927376fcf8e2c00011220e0015289069b52481a492]))))
          (.node
            (.node
              (.leaf 846 (packHex 0 [
                0x3000000000004cd62f2859a92f73ac7b0,
                0xc4b11ac25f42a8978a0413156a3afa9ac7b71b2401c80043,
                0x8602000311ccef8f4ee81af41030051d296095826a82b70]))
              (.leaf 847 (packHex 0 [
                0x29704003ec2a2ee68c37a046030c00a3d87020,
                0x5a4b18ebc4e4e28780000521820002d9b585c683995736])))
            (.node
              (.leaf 848 (packHex 0 [
                0x40000000000276179b9a912c1d544257b,
                0x5d1f20a31d84300d8a0600000000000000075b23a5118b42,
                0xba41b6720c0096802a0e8e080045295470d4dda37cf80006,
                0x9840400046bae7bf1bc90fd1c1040052e68699fa3c8c4ede]))
              (.leaf 849 (packHex 0 [
                0x8000000000000002024da92b,
                0x53dec25f86af832027a00b72638100048ef23bce8377ef1a]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 850 (packHex 0 [
                0x50,
                0x40ea60f1e4b30d999d039f9b10a137c0e01c8,
                0x908ec9774e318f61182cb0c09c072001a648e0c03d116c12,
                0xc9c3dbabc6801480018d8a0c004fc2b383fe42304a580000,
                0xb8306000a47b9d206155a32a80850002255149d2d8e2485e]))
              (.leaf 851 (packHex 0 [
                0x2b7ebe5e2af246576c1ea046031400a6b47020,
                0x895f1708728827fe800005218200036c3bb0b65f0d58d0])))
            (.node
              (.leaf 852 (packHex 0 [
                0x300000000000001c9cd8108ca5f07a110,
                0xda1709808fc03da848040006b9a47a603c5867e400ac000d,
                0x845040005a0d1ead2f848837c1030003989774ff5f627eae]))
              (.leaf 853 0x40002ec298a6648245732)))
          (.node
            (.node
              (.leaf 854 (packHex 0 [
                0x300000000000dfb8953d00a9d25bdd8ac,
                0x1dff1581c0419a5a89040a3fee8b6aa7850e22680174002f,
                0xd06020003783a49aba3aacc0c1030004e4dc19d923229692]))
              (.leaf 855 (packHex 0 [
                0x500000000000231743,
                0xb7155787979aed9dd7313618301412ec9080000000000000,
                0xaa50e354ceb63c93c46660b00878023308e0c008825c81,
                0xf3036066cf80178001ed8a0c004bb663e67af1970b580000,
                0xd83060012e0b6c4942dc9f2a0085000237b45090dac6e368])))
            (.node
              (.leaf 856 (packHex 0 [
                0x100a7d,
                0x94c8471f971719c0088000e26301000219f052a299c6547c]))
              (.leaf 857 (packHex 0 [
                0x1418999eb,
                0xb1bec01c8425023018400514438200064a3f5c7fb38076c6])))))
        (.node
          (.node
            (.node
              (.leaf 858 (packHex 0 [
                0x60000000000014ce4e,
                0x636cddb555bfb8803cb13417d013921490a0000000000000,
                0x3d6ab005305a6f9a559b920d80b28037e690101261ed8b8,
                0xc413359e4d00298004fd0c0c00b4682610b4c376b9780003,
                0x90406001301cadf887844ec7c1060004f5ed8001d5186f02]))
              (.leaf 859 0x383f20b48473ccf5c))
            (.node
              (.leaf 860 (packHex 0 [
                0xa000000000002c5160,
                0x74cd534ab64198bf9d11701ec41dfbe4a100000000000000,
                0x2a9430c72c4abeff241be20cc0a40030800e18006ad8db8,
                0xf2b409865e801b0002738a14000eff0b0af63b4f36300000,
                0xfc30c00043a2651eb340e5d8808b005d49b063283c9f01d0]))
              (.leaf 861 (packHex 0 [
                0x600000,
                0xa2413bff5cf14eda13045e30ea10540a6f8c9060,
                0x46782bd5bbdf67ac6c00014c206000652bcc8ae253e55ee]))))
          (.node
            (.node
              (.leaf 862 (packHex 0 [
                0x80000000001108498d90b22c,
                0x591617692e5b9261d742c400e50100212b591c0dde97c666]))
              (.leaf 863 (packHex 0 [
                0x100080,
                0xf9fc7e4de2b0b3e004200043828100060c623673c632fafa])))
            (.node
              (.leaf 864 (packHex 0 [
                0x60000000000000e739b70ec19e1179275,
                0xcde10e00f3c094dd890801032c34a1a55fa8810400f80018,
                0x4c50600037542d8b4595465a0106000236b24b3dda09aa6a]))
              (.leaf 865 (packHex 0 [
                0x1000000000000056e2ef415b5,
                0x41b27ee5c83186706d603e286482001654b5eedb47cff93a])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 866 (packHex 0 [
                0x400000000000b1d7ae8f1b2d64fd878f9,
                0x93f719422d424dde8a060000000000000002ad002dda8b54,
                0x12bb73ee09c073001ad80e08000e71128b3619ff40680004,
                0xe0404000c55e9b8126520a9700840003fa423e552d909f28]))
              (.leaf 867 (packHex 0 [
                0x400000000001022cb5ed0a88d7618baa5,
                0xdfff21a341c482700a06000000000000000c66ca930262dc,
                0xbd9669660c409b802c6a8e08007e1453a99382ddcb000006,
                0xd4404000bd50e4f498c8860341040006ddcdcf537a9cf89a])))
            (.node
              (.leaf 868 (packHex 0 [
                0x300000000011d260d5a5c44cb8ab28a72856f22,
                0x635c04bf734a045e3ad51b652c1ad5a10c02400062886020,
                0xf9daf7999462cee400003e1830002d3faf9e0741f881c]))
              (.leaf 869 (packHex 0 [
                0x18000000000000000b283566e,
                0x64342e2639d781f014c003e703840002e11e157c303b9f36]))))
          (.node
            (.node
              (.leaf 870 (packHex 0 [
                0xa000000000033a8b5fe933a43669b6,
                0x41b5ba723237444f9444a1200000000000171a050062a00f,
                0xcda74b2fe2382a90207329220000000000000032c7a496,
                0x4fdcadcef9bdb5c23820c00d3b620380000000000000010f,
                0x64c827b9f255f8aa67824019400565438603dc47cc56e867,
                0xd2bc7a009a001198305002ca12e8019bff713200001cb102,
                0x801185fe97de77f7511900002e86140039b1efb003ec2b67,
                0x1820a00273fbc0d208885576408a0015e1e2c83f9dce29c0]))
              (.leaf 871 (packHex 0 [
                0x100010,
                0x8b86649e3b5352e004200044828100022516da7f463e102a])))
            (.node
              (.leaf 872 (packHex 0 [
                0x6000000000000005fc6b277a25a42189f,
                0xe65d07e06e8027cf48080110e5fe7954941232240090000a,
                0x14508004c6e593eeb01e1cfd4107000867223506c0c1ce5c]))
              (.leaf 873 (packHex 0 [
                0x200000,
                0xcd3e3bbf1873a6215a48a307e06e40279d88020,
                0x57c361b3456987c340000a21820003b427008eeac0a548])))))
        (.node
          (.node
            (.node
              (.leaf 874 (packHex 0 [
                0x5000000000002a68c2,
                0xdd4caed9fba828787e31661d901c0c1ca080000000000000,
                0x1967b61d78b595e539edb60c809f002df40e0c007860429,
                0xdc319c3b66801a80025a0a0c006634c88d6cf8c232100000,
                0xf430600057a7ef5c1e8feb8fc0850003cd7b6014e69c6e36]))
              (.leaf 875 (packHex 0 [
                0x3000000000000005c3177a02565846eea,
                0xd58b07c06b4025ee88040029be1c5e467e1ba6a000900009,
                0xc0504000c4c1e0de29ad9c11c10300032eecab92dbf953a8])))
            (.node
              (.leaf 876 (packHex 0 [
                0x100000000000000,
                0xa11eabc7975f54899f39b1617417880c176101825e38b27c,
                0xcf082d1cf880330006ea0c140073c44412db055ad9000001,
                0xf840a0011b240c4f18bbbc1cc08900026ef088393fb70d3e]))
              (.leaf 877 (packHex 0 [
                0x200215,
                0xd21e87410189616005e0007c4283000672d1811a65520340]))))
          (.node
            (.node
              (.leaf 878 (packHex 0 [
                0x24f4db56070c774e80c8c048033400b1687020,
                0x3057201dc7c4eb5c4000054182000384f8dc411046e4dc]))
              (.leaf 879 (packHex 0 [
                0x200000,
                0x11bc6621d855f4915ee847709208840388788020,
                0x46f8a03a6bf2baf640000c01820028bac5ca2a7898842e])))
            (.node
              (.leaf 880 (packHex 0 [
                0x90000000000153a0c5729a9d8214e1,
                0x1a54ecb1e22c903797dca10000000000000273f8bbca00c4,
                0xff0452f14de1c81f9813c41121c0000000000000046aa844,
                0x53f854bfcdd6a941b016600707120311950281bb17b27edd,
                0x43007f0013fd18280192e7ec117f1669c95002d00038d142,
                0x802ef15c132c158d0f85000050881400f4c4690425cf2449,
                0x3820a002fffc739f419889c6c089000280877ba9443e58fa]))
              (.leaf 881 0x100049dd72878013db452)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 882 (packHex 0 [
                0x80000000000004,
                0xa951378ba5aa46aac9771ea20425781a3f3920cdaa0b41b9,
                0x17c9abee388048000c5c8c0800701fce60f9943e4ca80002,
                0xe8404000bf03a93f7e777438408400079ae79b84d9058610]))
              (.leaf 883 0x313c85f33558d8ef6))
            (.node
              (.leaf 884 (packHex 0 [
                0x50,
                0x545510431ff0e59d0b0ebeb0ca0d300750a4,
                0x9090ef4b31ef341f28e474c07c053000fac8e0c004d5a141,
                0xce27958b21801000010c8a0c00890f16f568a7147ed80000,
                0x8c30600023e42a6993ae55a780850004ea1f77aba2d61f82]))
              (.leaf 885 (packHex 0 [
                0x800,
                0x2e64cc6e1dbe5c5721b3178131401924156cac9,
                0xe000000000000013833fbf032a6aef68cc0a612410d006e,
                0xa1101800000000000000060fff7f2a5ff26058bb741080b4,
                0x23b41c280a1a1b501142d98d197003c0005c2142800ef1,
                0x63b200191f5e6600007688100009dcf7abace13eee580000,
                0x983080004976808421b77c39c0880003c4b29f1b6085efd4]))))
          (.node
            (.node
              (.leaf 886 0x3caf057c39b710b6a)
              (.leaf 887 (packHex 0 [
                0x30000000000000c233f3d7ff2622bebdf,
                0xe1950de0f2c093d4090400984522f9596c92c3ac00f80018,
                0x28502001d19c0f94f62be6010103000201a97b8d64003b4c])))
            (.node
              (.leaf 888 (packHex 0 [
                0x80000000000052742e25e3404a83b90050e,
                0x8319e240826ff8ca0e0000000000000f8b05e64a2d345664,
                0x52ea3e16c17080bad5901be3b1732035978a2022d81400ec,
                0x37f11c280a28572d26d21000a9d004b000860182001572,
                0x264850a0bdde10000a088100030dcf0917c15f372580000,
                0xc03080011839bf759ac341fb8088000e6b657fdd56a1be0a]))
              (.leaf 889 (packHex 0 [
                0x8000000000005985f6b04fd0,
                0x8f09b1b959a68b70f2e0eaa005010003ea664ac7585bf4fc])))))
        (.node
          (.node
            (.node
              (.leaf 890 (packHex 0 [
                0x800,
                0x34a0c95345805ca781c0160f4b1fe304c3f94dca,
                0xe0000000000000df8a91ddb747b6cf1da76161b81dc811e,
                0x8a92180000000000000010818cdd972f3404b5121c178126,
                0x50b51c2820795ea6352a64f1842005a000b5d182001df6,
                0x58aa8e891a4f6f0000cc88100015c09d9be3495859800000,
                0xe43080009d7ba90e867318c40108000220f6a51123972f84]))
              (.leaf 891 (packHex 0 [
                0x5000000000000f9887,
                0xcc857251333769ae8651761f701f16bca080000000000000,
                0x4573256af35b5ceaacb7720d00a70031dd8e0c01f4c2392,
                0x9b73fbbe4b801b80027f8a0c004031ad20924b1618980001,
                0x3060032cac15d8c062008880850002362f7d21eefae12c])))
            (.node
              (.leaf 892 (packHex 0 [
                0x6000000000000001f034eb1982ffb9842,
                0xbeb5072060401f96080800260146d25ef4a9d79800840008,
                0xa0508001c2e9863a9e8e4fb84107000a315fc35d14ac0afa]))
              (.leaf 893 (packHex 0 [
                0x600000,
                0x11f07e37465bc44e963e351d3d1d42ad8341184a060,
                0x2340a68e184477813c0002e420600020efe03459728548a]))))
          (.node
            (.node
              (.leaf 894 (packHex 0 [
                0x700,
                0x8f64bb8a823485347bfa83aa71701e8c1d9f74a,
                0xc00000000000001ae534220c6cfe28e747abe1241100070,
                0x839015459ad40677a792c814f804b800d5a8c10001272d59,
                0xaa1754c53680150001958a1000614f752cc7a94f87180001,
                0x80308004cc65349cfbb2d6540107000391c72ad6f2607dc2]))
              (.leaf 895 (packHex 0 [
                0x380000,
                0xa211c8d68377c8bd31900f768dc13ba16b0ae5060,
                0x1f849dbeb658d7d7ae6c5070ac0a94051160,
                0x80b36153933f0962db0e4d408405a80121c0e1000c0c1cd1,
                0x9f03b1cd4980180002058a10003db3aad3bcf0dc2b200001,
                0xcc308000b72f34a9098621dc4107000e304606ea0cb9eb64])))
            (.node
              (.leaf 896 (packHex 0 [
                0x700000000001284147521f,
                0x2ccd50ff656865c9141afc263bce50c00000000000009bfa,
                0xf5fc2a8443d794cf9830d00dd807ed089140000000000000,
                0x6c106b40963a4ee848d8a09c071801a498e2003bd38898,
                0x4c2470c009801d0002b98a2000fff24c5aad51592ff00002,
                0x4041000a213656f7b495f57e810e000e7aefa2d2c16006b6]))
              (.leaf 897 (packHex 0 [
                0x60000000000002e526,
                0x942c8901688974f4d0d10a13900e1a8490a0000000000000,
                0x4662322da8b1f0925387360c0097802a7e0e10073cbe7b2,
                0x670091395480248004000c0c0092c5c1a372317e1a280003,
                0x406001beacc8e7346da3210106000369018124bf424426])))))))

/-- Kernel-checked Algorithm 1 certificate for `834 ≤ b ≤ 897`. -/
theorem certChunk_013_ok : ∃ node : CertNode, verifyNode node 834 897 = true :=
  ⟨certChunk_013, by decide⟩

private def certChunk_014 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 898 (packHex 0 [
                0xc0000000000047a61dc0a6ef759f83e64566a2f43,
                0xfb03f867141400000000000000c1581a3a3190ea644b0e2c,
                0x2001c700a72c20204675537a74f2660dc5a0065000dbf181,
                0x800161c3501525be1547000090880c00eb02fbec8b7e9b5e,
                0xd8206000a9a78ff949b80c9880860002a282b2bd9fc13ae0]))
              (.leaf 899 (packHex 0 [
                0xb0000000000061b,
                0x6655b9208f9904e4f2cff917e2048207c84a140000000000,
                0x6bc92b4287942814920a67621a81c78109911224000000,
                0x60c0c4f6f7de19c89f2bf41d81910087af204000,
                0x1d23fe6b08badd15ed9e3821016200455238,
                0x704f65b5780f6277c8422009c0011b4306001d7544703997,
                0x8c704a0044000486286002d41c4a564b508ff2a000093103,
                0x2d2fe8ba49c4c9d5df0000128618004767c1201a5ac9e1,
                0xb820c00037c856047157a205808b0002b9430999c70fb588])))
            (.node
              (.leaf 900 0)
              (.leaf 901 (packHex 0 [
                0xa0,
                0xda24d45dd7fc42e5f35a1ad0d40e40084fb0,
                0x911934722743e101c3d99b40840588011598e18002a2385f,
                0x7353feb60580110001218a180099d18d15c95c715b280000,
                0x9430c001c12f057446bbd729008b0002760b826efad58ffa]))))
          (.node
            (.node
              (.leaf 902 (packHex 0 [
                0x600000000000d7dc2b,
                0x6e4b8a760eb54ab75cf17a1fec1fe164a0a0000000000000,
                0x549961d0997f2a3f809c5921040e40053d590106ced4feb6,
                0x4289f1756e80328006e38c0c0069e18c211eb5fbdb980004,
                0x84406000be3f6fce1d2379eec1060003b16684bc85f5cd76]))
              (.leaf 903 (packHex 0 [
                0x6000000000000499f0,
                0xbbce27b70b0fde605a510c13a00e2ea490a0000000000000,
                0x14c4a7bafcc414dc83fee60c0098002aae8e10056a8143d,
                0xb0478238a480248004038c0c00d6f42dbd46d1c350700003,
                0x4408003706a468c9e3836d1c106000405fb4943f748c28a])))
            (.node
              (.leaf 904 (packHex 0 [
                0x70000000000136f6281401,
                0x3459f96b225b8689151b2026933250c0000000000000bd19,
                0xd48f680d95994efe0890d00de807fc1c9140000000000000,
                0x60d2007bf788ae1323a9209c072001a718e2000e67b540,
                0x4ac1165c0f001d0002bc8a1c0042efd6723d19d168200002,
                0x444100042a2997b2061dbc7cc10e00a29800c0adb62ca842]))
              (.leaf 905 (packHex 0 [
                0x380000,
                0x1b16708c73491fa3ec79b2147b8dd13dc16f1965060,
                0x2020f7f29b5cba406746f930ac0aa4051d70,
                0x80b62b49d4a50a619eceafc08405b00123e8e1000470d2d4,
                0xfb35e893df00180002088a0c000e7da1bd1143a0fdb80001,
                0xd0308002d82ae11b7bef77374107000363c00feeaf9bf64c])))))
        (.node
          (.node
            (.node
              (.leaf 906 (packHex 0 [
                0x700,
                0x1402df2e86a102bbdb1d068ed1721ecc1e053ca,
                0xc000000000000012e03e9d9f71872575c2bf61281118071,
                0xc590177e1e908932e675db0f4804c000d790c1000461b7d8,
                0x497a42f48e00150001988a10004d9d0a855903ba17680001,
                0x8030800e9cce66e69719147201070003efe901dda5609db6]))
              (.leaf 907 (packHex 0 [
                0x800000000006a4ce9e43366a,
                0x195d4536369d8fb17b21ecc6a5010002e450b088be73cfe2])))
            (.node
              (.leaf 908 (packHex 0 [
                0x60000000000000053263d2816ffeee00e,
                0x351f07406100200e88080005f9b70d8daa2b03b400840008,
                0xb4508010e873ebfae77b77dc410700056753142c10ed921a]))
              (.leaf 909 (packHex 0 [
                0x40000000000344a4f0b74b9cfba02911b,
                0x7b8f2463a08564ee0a0600000000000000159dd65decbd97,
                0x4b2f0e3e0d00a88032b48e080054c971dc9699e90ff80007,
                0x70404000286d7dfadb7617a601040007358991178b13ef62]))))
          (.node
            (.node
              (.leaf 910 (packHex 0 [
                0x800,
                0x683b92018767486eba4ac7c9f2043110414060a,
                0xe00000000000020f6abc78655b010f4a2711e1bc1e30124,
                0xfb1218000000000000000977c772f1c8065aeb20ec178129,
                0x52371c2819cfe8147a6be6f333f005b000b8918200079a,
                0xe9e1660d8429c50000cf0810002c1074b681fe5b2d180000,
                0xe83080005d52d5bb0f5375e541080003fc7991cbf2356352]))
              (.leaf 911 (packHex 0 [
                0x8000000000000000eda4e015,
                0x9d3e81a767f082801dc0071aa381000364cc1b9c69adfd26])))
            (.node
              (.leaf 912 (packHex 0 [
                0x800,
                0x34e4c0e09d4dd0bac854e9f7b1a224b4283b08a,
                0xe0000000000000c2cace48068ef69e6c654d617017680bf,
                0xe210180000000000000010db68e0717794c97ff1bc1480ef,
                0x39331c280ae6451db519661ae53004c0008861820015d4,
                0x7bb0c6afa9d6cb0000a288100023c6364341fb37bb700000,
                0xc030800520e18b57a76f1052c088001d504efd44ff5185e6]))
              (.leaf 913 (packHex 0 [
                0x80000000000000014cc8ec77,
                0xde2a64ee4be182a01fc007eb63810002ff2cfc8ed18aaffa]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 914 (packHex 0 [
                0x400000,
                0x3adfc24fb3d24efe5c86c507e06d80273608060,
                0xe07b4143b3173fd0300000a01850005c8c84c70283285e8]))
              (.leaf 915 (packHex 0 [
                0x800,
                0x126e2f1e3b48eb2e759ea6eb914419bc16462c9,
                0xe00000000000000f335ffe8d21dd14323ad1e1281128072,
                0x611018000000000000000451ea07a8f908e15d390c1080b7,
                0x24b51c2803e00cb6e7eac2c189f003d0005e41420012da,
                0xffe110a81309af0000788814013eff524d15bd77fc580000,
                0x9830a0022584515da51c5d9dc088000a8e2891b0be4c32f0])))
            (.node
              (.leaf 916 (packHex 0 [
                0x43b22d6511f82b1ad6a2404002a400812c7060,
                0x54839e42b87e9ca2bc00004818500025ec93c090a5bcff2]))
              (.leaf 917 (packHex 0 [
                0x600000,
                0x39e7712ce8b3a93790fbc5bf10813300da7e89060,
                0x1a314087cb8080174400017a2060003ead912ec6d2a514e]))))
          (.node
            (.node
              (.leaf 918 (packHex 0 [
                0x423818ff5bbf7d14d07ac024c0066406020,
                0xef16aab1487944c0c00004018200035bd4fdc03bd51806]))
              (.leaf 919 0x2f636a746642765d6))
            (.node
              (.leaf 920 (packHex 0 [
                0x900000000000885e90b0620313848d,
                0x8063f671ee2e2c3afccca100000000000003149f94e7b497,
                0xb37f4c472221d4209814d16121c0000000000000085a0f3d,
                0x5c86ef313ae09d41b817000758d20325b5fef8f282c2fce1,
                0x6d00820014be182801abdae6799757e981f002d0003a9142,
                0x80545ab22be3f710208b0000528814001a451e4c15b6f71a,
                0x6820a0006b9fba429cb6f65c40890012515f474e8fcc1c0a]))
              (.leaf 921 (packHex 0 [
                0x8000000000000005372efbce,
                0xf31998fbd3cd83502ba00d6c43810005c11b61e3d284f726])))))
        (.node
          (.node
            (.node
              (.leaf 922 (packHex 0 [
                0x100000000000001d7a97b14c7,
                0xdb029723571d86c07520459704820003761dd8edd8860dd0]))
              (.leaf 923 (packHex 0 [
                0x60000000000002e1dc,
                0x28e9b70d57675d7ada911a150c0fec8490a0000000000000,
                0x3a882e64c0d2ced429b1c60c80a1002efa8e100a7cb72a0,
                0x12ab98300780268004548c0c00827a0b8e5229beae780003,
                0x304060021477cc41fa630ab0410600086739768d61212c2e])))
            (.node
              (.leaf 924 (packHex 0 [
                0x100000000000001,
                0x9acf47f7f6ef0ce5ccb4b3e17c18700cde210184edfc4e80,
                0xb33b59d948803400073a8c1400cf0130832c9c985c380002,
                0x440a001c1808489e6d3aa83c0890028bc83844ab6f8274e]))
              (.leaf 925 (packHex 0 [
                0x6000000000001c1f4f59a4bbb76840e44,
                0xaf0f1741f081e6c14a080febfa017651095518cc018c0035,
                0x58606001c6e0478d1ed517c64106000222f8f279af046372]))))
          (.node
            (.node
              (.leaf 926 (packHex 0 [
                0x8000000000000000b0fd9104,
                0xde025d0eed7382701c8006a0e381000f9a411b065183d680]))
              (.leaf 927 (packHex 0 [
                0x30000000000000222b0ae24c47abebdbe,
                0xed030a209c8047284804001292bd97cd510dbdfc00b8000e,
                0xcc504000b3ce706fe36cb272c1030002a6a6dba34c9b6242])))
            (.node
              (.leaf 928 (packHex 0 [
                0x400000,
                0x52c183cd5ac60e77042487ad10212a40d03b89040,
                0x3ce2baddc29a37e4ec000170204000b084a5733440d417e]))
              (.leaf 929 0x1000493b61d4f600f7cb4))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 930 (packHex 0 [
                0xa0000000000299b9287d1ac3b18513,
                0x6052a6d24a3ab057f354a120000000000011972093de77b2,
                0xe4a70598c2624c2ce823778922000000000000008e67e6c6,
                0xf2d9f4d1d93f5cc25022500e4d620380000000000000020f,
                0xe0999f1c5cc15c3b8982501a4005c4838604d56a87d5072c,
                0xfd24b800a000129a305003e58404440b2620b2a0001e0102,
                0x8009fe0c06c1cc081713000030061400b947d264c1cad726,
                0x820a0066a82557a63e3ee63c08a0004c6d9b2bb2cd35a8a]))
              (.leaf 931 (packHex 0 [
                0x200000,
                0xbbfc7443ced8bfc3856c321e31de2c4836fec8a020,
                0xf7984fe7dcafbb25c0002f62020003243b9eaaf00193c8])))
            (.node
              (.leaf 932 (packHex 0 [
                0x400000,
                0x2a9c7d12f8c1eba5e971a9c311c154c103d4c9040,
                0x32d7e3601d85c9fd3400019c2040004e05900bd5351ded6]))
              (.leaf 933 (packHex 0 [
                0x6000000000000002770c176ccaf49,
                0x117ff3760c80a1002f060e080037c5f7800227833fd00007,
                0x104040051b95de7cfc4d5768c10300025a7099d34a86a43a]))))
          (.node
            (.node
              (.leaf 934 (packHex 0 [
                0x300000000001d42c522ec22b834d2c0a7,
                0xf0b71ee2e4c3b3d90a0528ddb4e7ca22544ff7fc02080053,
                0x2460200024eefb25e73c6c438103000570cdcda64beb5ea6]))
              (.leaf 935 (packHex 0 [
                0xc00000000003aafd6aea0555d62b7abe1069e44069c093d,
                0x2a14140000000000000e0c4bccb9fe2983ee2992f42b82b6,
                0x1518d20217f8556bc2bcf7bdaba7008e001816181800bad,
                0x752f6b39cb33310000dc080c002c65afcf679eb891700000,
                0x7c30600015c2f15ec320da414086000298cfe439e4a2349e])))
            (.node
              (.leaf 936 (packHex 0 [
                0x5000000000008a34a5,
                0xfb16d8d5dbd5c59e431c628fc305d74a080000000000000,
                0x89f24aa0bbcc6a0cbd95760f00ce0046e6100c0237d99b7,
                0x21704030e5002000033f0a0c05e8cdc82efc95e9b3100001,
                0x30304000293c4d07a844c3a8c08500063818551bd9daeb0a]))
              (.leaf 937 0x100021510bd9d045decb6))))
        (.node
          (.node
            (.node
              (.leaf 938 (packHex 0 [
                0x80000000000001,
                0x4a7b060fe7b6ab680764e5a1dc217815be0120ddfa003dce,
                0xdbcdf5012d8042000ab48c08003bed77b3ebfccce1300002,
                0xa0404000151f7f2418d1cf9980840022791e1f93b412f566]))
              (.leaf 939 (packHex 0 [
                0x3000000000000004839d40823cbd88e18,
                0xebd707c06c00264a0804002f9b585f1cd4b5f7a000900009,
                0xc8504005034f5889b295bf61c103000342d1d2e4da54b16a])))
            (.node
              (.leaf 940 (packHex 0 [
                0xa000000000009222c2,
                0x8d08908db1a01e9ac871862154224328a100000000000000,
                0x25af5ee38c25b523e6b0ee0d40ae8035cd8e1802a95fe07,
                0xcd8139a7f0801c8002a38a180035bd1a040c434c79f00001,
                0x830a0007f4784a8ac3254a8408a0005f80774356d176728]))
              (.leaf 941 (packHex 0 [
                0x30000000000001604184b127f,
                0xa4ebf8e284287f0920064782486000203db387e03413166]))))
          (.node
            (.node
              (.leaf 942 (packHex 0 [
                0x30000000000000026081d1e63996a2a73,
                0xb443074062c0211a8804000f8af546711a40314400880008,
                0xe05040009fddeefd984169e98103000a160b197a66287fde]))
              (.leaf 943 (packHex 0 [
                0x60000000000001c991,
                0x61ef28b70a21f89015713e18f8152c6890a0000000000000,
                0x5c682b48ce4f3c626056d60e00b9803b8910103ecdb142a,
                0x572fac6180802b00053b0c0c008030d40ef225a4b2680003,
                0xac4060032fd358f590d855c9c1060002d0b4eed7810be642])))
            (.node
              (.leaf 944 (packHex 0 [
                0x300000000000017d178751b07afcada9d,
                0x35a70f010d00af2ac90401a348767d038e828cd80108001a,
                0xf450400a06995847ed35e6bfc1030003027d07f42fbe6f56]))
              (.leaf 945 (packHex 0 [
                0x300000000000000a9a7ab24b46b2d5196,
                0x69650b00af4055e74804004ef7c6823d1a39324800c40010,
                0xc05020004778241a6e1e1b7b810300039623a2e5759f365c]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 946 (packHex 0 [
                0x1744ff,
                0xe7083400771bcd601360037f6301000236be5812954c2840]))
              (.leaf 947 (packHex 0 [
                0x20,
                0x55e8fa0427e67a570c0003bc201000467ed57e25c5c6522])))
            (.node
              (.leaf 948 (packHex 0 [
                0x3000000000000014e89b17e7c63b4a170,
                0x92b70a209c8047160804003ae369e9db43ddb5ac00b8000e,
                0xc4504000ae6fa732aab7030e0103000236798de4b29af6a4]))
              (.leaf 949 0x400020041ad0ac618734c)))
          (.node
            (.node
              (.leaf 950 (packHex 0 [
                0x300000000000000ee1392f5f609022dc2,
                0x47c309a091c03f12880402e2cddc77ee8879843800b0000d,
                0xa0504000dc33f1e87a64a8e4c103000371a33f2ca57751de]))
              (.leaf 951 (packHex 0 [
                0x200000,
                0x36d801b1644977cd9c49c25cf0b40b5c05b3888020,
                0x15ce1d29a9dd4f9c6c0000f418200078056cca9b8bdb202])))
            (.node
              (.leaf 952 (packHex 0 [
                0x80000000000000,
                0x7d3cc29a8555bb65d0b4b3e17c18880cf83900c0e442b0c5,
                0x85e4b4fcd80348007430c080005439db2550a12c6a80002,
                0x8404000f8c7413287f2ecdbc084000b7db5baef997b73d2]))
              (.leaf 953 (packHex 0 [
                0x10000000000007ff7aa9d1b66,
                0x473d4b6ee26a8b90f7a0f24f05020009cf2518e683ef1436])))))
        (.node
          (.node
            (.node
              (.leaf 954 (packHex 0 [
                0x200000,
                0xdf3b53ad6866fe9ec92450680538018f107020,
                0x38a700caf81494b83c00007e182000498e07123d8a53e1e]))
              (.leaf 955 (packHex 0 [
                0x200000,
                0x703516d23421547d083e79891561bc41946f09020,
                0xc10395f9e0d9f5a8c0002002020006fcb5c27055137d00])))
            (.node
              (.leaf 956 (packHex 0 [
                0x1273f9bd2,
                0x81eb045b21d1020015a0042a23820002e2fb2836b01133fa]))
              (.leaf 957 (packHex 0 [
                0x180000000000000,
                0xe242dba1d42e718419cf8ce1b81dc011e199227f74bd83b7,
                0x2407164b8803c80093d0c20012c85ec356d687bce180002,
                0x604100030a733c940be7441d808e002a4a76e37caa4de19a]))))
          (.node
            (.node
              (.leaf 958 (packHex 0 [
                0x80000000000000337306fd8a,
                0x3bf97e0f21e784603f801912a4010011154aad49ceceb436]))
              (.leaf 959 (packHex 0 [
                0xc00000000000695da08b52713583c5799a4ba31c4,
                0x47847a639414000000000000001d15fa7558ab335fed7be4,
                0x2181e300b87820216d2980449513b30fc53006a000ed7181,
                0x80018ee112e48c1e7632000098880c002a321e7ebce127c1,
                0xd8206000df0914bbaaea76840086011ca7130c3bea08517c])))
            (.node
              (.leaf 960 (packHex 0 [
                0xb000000000008fb,
                0xe1fc5838f2648c5dbd13251902278243d8ca140000000000,
                0x514260effc3b27d6a4a202c21bc1e30125089224000000,
                0xb0c34e79ce0edaf65d44fc1e81a7009416204000,
                0xe491a5f3ef7373ed9f0f8220172004ad638,
                0x72450174053b96b44388c00a20012e83060020b53d4f455e,
                0x850b200460004c6286002c7d429c54677f63b600009a103,
                0x1f4f0d4453aa9f41b200001386180028e026801ddfcbbb,
                0x20c002b3757299b3ea0656808b00024d1506fa082ec7c2]))
              (.leaf 961 0))))))

/-- Kernel-checked Algorithm 1 certificate for `898 ≤ b ≤ 961`. -/
theorem certChunk_014_ok : ∃ node : CertNode, verifyNode node 898 961 = true :=
  ⟨certChunk_014, by decide⟩

private def certChunk_015 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 962 (packHex 0 [
                0x300000000,
                0x4a8424d75fefebb649595b408dc1096a276447d60a58a0,
                0x2ed1656d2b8a4d126992c88f0de0f1c092b84,
                0x9110dd772e35e0fdcd7221808805c8012ba8e1800ecb9e80,
                0xb6e6d4b8f380118001320a1c01aceff7a1d4c124ab780000,
                0x9c30c001e2b882876680060d408c00634f29846a99cb430e]))
              (.leaf 963 (packHex 0 [
                0x6000000000004210c7,
                0xf5174690a68485fd71318e225023f2fca0a0000000000000,
                0x4f8d63a28304cf2f5f996be10c0f1805c7d901341920a90b,
                0x9e7cc01e0803500076f8c0c002bafe118572143dc000004,
                0xc8406000519f2498641c2d7241060042a239e58288d393b8])))
            (.node
              (.leaf 964 (packHex 0 [
                0x100000000000000cb2db3a61b,
                0x1ce212398864841039401524e402000391807066e79217bc]))
              (.leaf 965 (packHex 0 [
                0xc00000,
                0x191e9989574eca2573e92f970dc0ef00900b89100,
                0x1b366460a416d8a955400013220e000671d835babc70a052]))))
          (.node
            (.node
              (.leaf 966 (packHex 0 [
                0x4000000000001a97f71952d8c19556bc6,
                0xfb351dc2bf03647b4a0600000000000000096e8d542d478f,
                0xe0797bb60b40888023b78e0800546d6aed82a06a69e80005,
                0xe0404000e99e84d1e71630f04084000582d4c988d46facee]))
              (.leaf 967 (packHex 0 [
                0x8000000000002920c0c53f95,
                0x11f268e0ff8489c0c360a342c4810002c238034e0eddc15a])))
            (.node
              (.leaf 968 (packHex 0 [
                0x80000000000016,
                0x71dced6ba554a8088565436200252019d7d120caa67ab82c,
                0x3aaef55e648047800c2c0c08000fc7da0d96e8fd58880002,
                0xdc40400148d3321d37732a2b40840004d8959e8afbd44102]))
              (.leaf 969 (packHex 0 [
                0x200000,
                0x1b9ab14a2ef4976579deb05003b000e07c7020,
                0xc81ba263d390e6d800005e1820006a24711493bccd17e])))))
        (.node
          (.node
            (.node
              (.leaf 970 (packHex 0 [
                0x200140,
                0xb854853db85500006a000960283001dc72728a9d3730f7e]))
              (.leaf 971 (packHex 0 [
                0x10c2a3,
                0x48db96a26d8e44600f00024463010002b858d0bd96e0d5dc])))
            (.node
              (.leaf 972 (packHex 0 [
                0x400000,
                0x7805993e57fd4207b332259281216338446ca68a040,
                0x2523c5611d6d32217800035a20400022c9f0ad452b7e246]))
              (.leaf 973 (packHex 0 [
                0x30000000000006763d9121722e9ad26ee,
                0xd66b12416481183489040a6c81cc511aece20818013c0024,
                0xcc60200abcf59523cf2f78e981030005175f8a1269a180ae]))))
          (.node
            (.node
              (.leaf 974 (packHex 0 [
                0x800000000000000169b14da8,
                0xe653a42a92ed82a01f4007b223810005583275935ad8af80]))
              (.leaf 975 (packHex 0 [
                0xc00000000001fe412daaa86698fec8d6b8f963e45,
                0xdc078f2914140000000000000531ec8eaf1a2ac6a4321a24,
                0x288273011d3e20208a4936d3fd05edc10e00083001505181,
                0x800a675824a631e804290000c6080c0018a3652da3bc5ccf,
                0x82060006d93ba8238fc602e4086000f978be93956c42658])))
            (.node
              (.leaf 976 (packHex 0 [
                0x200000,
                0x454fd5cd15d807a84ee8917b14619e01679b49020,
                0x29b6a6ce87dee782640001e220200049154900ce2bb7d06]))
              (.leaf 977 (packHex 0 [
                0x1000000000008ce2d631c81a3,
                0xc5898c39b1e38f516ec1d23765020002cb1561b9c1d7cbe4]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 978 (packHex 0 [
                0x3000000000000011826211412e6c63a02,
                0xfa2b07a0694024ae0804004bc3939f7b5f0ca664008c0009,
                0x7c50400061b73b0183b06afc8103000279a4c41738f169d6]))
              (.leaf 979 (packHex 0 [
                0x3000000000000096c82feb9185d403078,
                0xa86f0c60cd406fb4c80400b996dc001d4f0b0f8c00dc0013,
                0xec50200019537feb89bc572481030005c1ed2da1101ab2c4])))
            (.node
              (.leaf 980 (packHex 0 [
                0x400000000000c1849970418a05dfb6e0d,
                0xeaaf1c028602f2a28a0600000000000000056d9d76be3e60,
                0xf84794be0ac0800020200e080035bca3d3a1ca5470580005,
                0x784040005c347ac9824dda62c0840002b90ef7aabaf29d00]))
              (.leaf 981 (packHex 0 [
                0x1b266541d,
                0x1b40c76883ae024018e00546a3840010434c25f58566c4ae]))))
          (.node
            (.node
              (.leaf 982 (packHex 0 [
                0x80000000000000,
                0x487c2c4704650cd534b801e144139808e9a100c1e8be0648,
                0x1824ed5076802c0005790c08004bf2da3c198e9399880001,
                0xac304000771878aac2182187c08400030a950fe3d51da52a]))
              (.leaf 983 (packHex 0 [
                0x300000000000002758fc44a0a2d70b4d2,
                0xb6f10b20b1c057fb4804009fb3d4d48e7db44a6c00c80010,
                0xfc50400108aaa165907bdbefc10300020d8823e184b5cf36])))
            (.node
              (.leaf 984 (packHex 0 [
                0x6000000000000005cb09a76c13553,
                0x9318ae8e0d80b10036ff0e0800723c8f4a9800a3e4000007,
                0xd04040001119218b861ff637c103000261f6aa2ec8ac7d02]))
              (.leaf 985 (packHex 0 [
                0x60000000000000849be6047c71261fe10,
                0xa7ab0be0c38067128808008a36d984f371e4562c00d40012,
                0xe050801c28b112f1f5e805fb0107000f5ae352e0052cd1cc])))))
        (.node
          (.node
            (.node
              (.leaf 986 (packHex 0 [
                0x800000000000dc302e3df59d8f285e6e4,
                0x5d431b426c42c0fcca0c000000000000000b3870bc5868fa,
                0xded98ed20a807c001e850e100158df03c88a8aa021780005,
                0x484080011af10d09e30c3a7cc08800035410ec70f65a6ada]))
              (.leaf 987 (packHex 0 [
                0x380000000000418dcb247b,
                0x239431f3ba55bcf8e614ec1905c650600000000000005d80,
                0xeb7bb30e0fd3a8c781b0b20b1c057f9880a0000000000000,
                0x2edbc1970c9f88ce795fa08805e8013548e1000dd61087,
                0x70eb5d51b7801900021f8a10002c6695598eda8a3fe80001,
                0xdc306000133f8a4d65767316010700032e294aab996dc6a2])))
            (.node
              (.leaf 988 (packHex 0 [
                0x40,
                0x2468fda343ad657b580003ce203000391634821390d0176]))
              (.leaf 989 (packHex 0 [
                0x180000000000000027daf5721,
                0x767aba0b73db82b01fe007fc4384000b9e75f176817399dc]))))
          (.node
            (.node
              (.leaf 990 (packHex 0 [
                0x600000000000583b43,
                0x7342c7c42395f14054d1721ec81e02f490a0000000000000,
                0x1629f2ceec13f914536552e0fc0dc804f8310102610ba8dd,
                0xa4a357552e80318006950c0c004baf6b3371d53c2d180004,
                0x5c4060403c8c0580c60dafbc01060003acb536292b207b32]))
              (.leaf 991 0x39bff9c14ca70a6c0))
            (.node
              (.leaf 992 (packHex 0 [
                0xa0000000001424610446f87f01b9ec,
                0x5e7b8a32623e3460e3a0a12000000000009943f136816dcf,
                0x32119a414862642f4826a759220000000000000047d8ab5c,
                0x6dbbccc67afc8c426023f00f6bb2038000000000000000dc,
                0x5e219660fb2f5e9dd482601b400626e386057a4d12e247a0,
                0x49a28000a60013a2305001d5588a47ef2bedcba0001f5102,
                0x801bc45285dab0d2e55c0000320614007f12f57f5fe0365e,
                0xf020a001293cf79ea2cb13d7c08a0005d0187bca64832e62]))
              (.leaf 993 (packHex 0 [
                0x50000000000001594b,
                0x296cb87d1ff223fd2d711614bc0f89709080000000000000,
                0x27dfb1ad7ccbf876acb620a4077001c868e0c02a8b3e2a,
                0x1524c8a69400158001a30a0c00341e0e27d185c472300000,
                0xc030600110957c1fd509417f4085000270793bebc00a8556])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 994 (packHex 0 [
                0xc00000000000ea130d5b8ab817eb45756b8ce3945,
                0x368638e5141400000000000004456894027129136ab5d87c,
                0x26023900f267202176f0649e394b4a067f00079001271181,
                0x8005a9f1f3cd8d888f830000b3880c0059f83112810e01e6,
                0xd8206001e2ae4c7af6abfad9808600039d477dfe8ca9bed6]))
              (.leaf 995 (packHex 0 [
                0x200000,
                0x230722c4e1a08d91fb4fb046031800a7c07020,
                0x745d7add62aa918280000521820014e1ee9121c0782786])))
            (.node
              (.leaf 996 (packHex 0 [
                0x266936ff436d2038cfd4e046031000a4207020,
                0x2b26ff655f0932b840000501820002152b6d55067bee04]))
              (.leaf 997 (packHex 0 [
                0x400000,
                0xf5888051dbfd26a7e932d9ae872523bd05acb58a040,
                0x29c05539b65f5c71740003ca204002666c2d74a701937a6]))))
          (.node
            (.node
              (.leaf 998 (packHex 0 [
                0x200000,
                0x21df50460a98c2f447e453cf11414700f29449020,
                0x12c45c76915d75aa7c00018c2020002d2e2f8eb1295e616]))
              (.leaf 999 (packHex 0 [
                0x200000,
                0x717586ebe1b708e70b588f0900844035c208020,
                0xb237e802f0f388d380000ba1820010fcd922638533d6f6])))
            (.node
              (.leaf 1000 (packHex 0 [
                0x400000,
                0x235733c0be103b10a75ac306e05a401c6b47040,
                0x608c9a96b4f5593780000861850029c13ea77493072d2e]))
              (.leaf 1001 (packHex 0 [
                0x3000000000000ba2da6c4d56e9a05de08,
                0x3d0713a187814791c9040f14f4bb402b6c7e3adc01540028,
                0xc86020012c9f84091ea3c3e8010300051617a9c764fe3be4])))))
        (.node
          (.node
            (.node
              (.leaf 1002 (packHex 0 [
                0x200000,
                0x1152853112c101a3476e5fd0b00af0055b488020,
                0x154ee2fff9143af1d40000ea1820002371f392181e046be]))
              (.leaf 1003 (packHex 0 [
                0x80000000000000,
                0x31377f405fc06070e87b1fe14813e00922a900c16ea48485,
                0x639ae48b2d802c8005920c080062d4155cd3486383580001,
                0xb03040007bc6138b97ab8085c0840004e541c6ca5adc8d8e])))
            (.node
              (.leaf 1004 (packHex 0 [
                0x22424e,
                0x2fddf64eeff16fe0116002eaa303000db769b70682bb579a]))
              (.leaf 1005 (packHex 0 [
                0x600000,
                0x52eb9df92b86ffac2f1bb4b1b1781fb01f7c2c9060,
                0x5f623a7bd3086d618400023a206000369dea5f0f849c23a]))))
          (.node
            (.node
              (.leaf 1006 0x18c0d50ff958f7e784)
              (.leaf 1007 (packHex 0 [
                0x3800000000016e2eb4ef27,
                0x29d0314d2113c549221cf02af85c50600000000000010a63,
                0x6ede9984784e14a102f0da0eac08bc7090a0000000000000,
                0x44e7e089d7ecd50a146ee60a0077001c6a8e10062de5528,
                0x9130095260801e0002e38a10006443f7ea4d02df65e80002,
                0x58406000507f24d41d6772e1c10702ae5a38a54879dc7836])))
            (.node
              (.leaf 1008 (packHex 0 [
                0x800,
                0x1c3f7ada0f8854ff9b84300791541b8c18efe09,
                0xe000000000000023c94f2613f12de006576f6134123007e,
                0x1101800000000000000068d6bf285a0dd9403ca2c1180c0,
                0x27cb1c28014823425a4c15919c2003f000648142801e8b,
                0x39904d4b793e0700007e88100001666e824eae0cce600000,
                0xa030a00362651f3479ffa980c0880032e12fad1b5669f1f8]))
              (.leaf 1009 (packHex 0 [
                0x600000000000022bd82ce54e37c559225,
                0x14470f211140b3d5490808c902c208ae24be823c0108001b,
                0x54506002b56a6673e8c4c63181060002d7b74db728771144]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 1010 (packHex 0 [
                0x60000000000a44a107d5cb5b9ae9d4df9,
                0x23eb2043124416e24a086a3bf523467ea48b71fc021c0058,
                0x706060003e0e7fe1acb1c7ad410600020e443628f7b9b242]))
              (.leaf 1011 (packHex 0 [
                0x80000000000000,
                0x1d541e747f85f91defa153e13c12d00852e100c1b03ed3a2,
                0x34b7f6314002b0005318c0800115453a97965ab0f880001,
                0x9c3040008db93d508d70b2c7c084000352f4c87f34941ad8])))
            (.node
              (.leaf 1012 (packHex 0 [
                0x200000,
                0x10db6c065087380fec1332e6118220cc215b3ca020,
                0x4a3908fdf224845dac00024a20200043416c84cad57d352]))
              (.leaf 1013 (packHex 0 [
                0x30000000000000161aa0b7977,
                0xf3aa8ff03f4b86a0712041a1848700073e21af6dda73944e]))))
          (.node
            (.node
              (.leaf 1014 (packHex 0 [
                0x494353cd78602c77e43340264006d1c6020,
                0x3a8809046b3b0f71280000421820005ba84501e1ae9f704]))
              (.leaf 1015 (packHex 0 [
                0x300000000000013fd531779322c9feedd,
                0x9f450c20ca006cb3c804004f5e2dd2c7ca33441400d80013,
                0x88504001696d2a471eec6218c1030002e0e81a78653d26fe])))
            (.node
              (.leaf 1016 (packHex 0 [
                0x700,
                0x8808ecc668ae7064cd5ab7a9136182014005c9,
                0xc000000000000018b7537b54b66f0753e6a1e0fc0dd8050,
                0x1c1014cc5c427e083086cae74803f800a068c10003c26d0d,
                0x557bcba1ef00120001410a1000acab77b8570c8af9e00001,
                0x403080004c56cd155d2b066001070002678aa86286e674a2]))
              (.leaf 1017 (packHex 0 [
                0x10213c,
                0x51cb58efa4f28a00b20016223010002663d8d6c38b965f2])))))
        (.node
          (.node
            (.node
              (.leaf 1018 (packHex 0 [
                0x10000000000000035febcaf9e,
                0x5b548a56407f84403dc018000402000d60bd5985e4dc0086]))
              (.leaf 1019 (packHex 0 [
                0x102276,
                0x4bd3a4243c3afc400ce001c54301000299561a5831f62632])))
            (.node
              (.leaf 1020 (packHex 0 [
                0x700000000011602f072934,
                0x666715ce6e2453a9371fec32993850c0000000000000f587,
                0xce48c41f5167014d5c10e60ff40a0be89140000000000000,
                0x6991fa2fa52d3bda8328e0ac07f801fea8e20095bc81f7,
                0x8bdc5a18e5801f80032b0a1c00cb51db193121c7abd80002,
                0x8440e000976305dee71bc537c10e00042d024c7b958ef230]))
              (.leaf 1021 0x20007efb8c7fac3bb01aa)))
          (.node
            (.node
              (.leaf 1022 (packHex 0 [
                0xc000000000008e44b6c90687548c1461f64163444,
                0x9705080f141400000000000000cd7ee9b1f91c14128eba44,
                0x2301ff00caec2020b20159713076667edbf006f000ffb181,
                0x8016cb06925872eddcf70000a1080c000fda3f407862b4a5,
                0x782060006a3953eda9fd9b774086001250eaa637c7d2ea52]))
              (.leaf 1023 (packHex 0 [
                0xb00000000003a0b,
                0xf7538056a22bb993f10fa31a224bc2849b4a140000000000,
                0x33924487838763b88f7d1cee1cc1ff8142541224000000,
                0xa09110054f11e46aa0c0d41f81bd00a12d204000,
                0x1011527dc5ffeb2cbc425823018200509838,
                0x7031ac9b3e193f453017200a8001426306011ef8a04985de,
                0x7418c8004800050828600854ebaa674d423440c0000a1103,
                0x1b1c735b8dc7aeb9520000140618001f335b5bac92bed7,
                0x9820c003651495f9007a7a79008b00068127923c99cd392c])))
            (.node
              (.leaf 1024 0)
              (.leaf 1025 (packHex 0 [
                0xa00000000000038682,
                0x693474e985f74b373c70e610000a15fc9100000000000000,
                0x824f87044d43f9bef91ee08c06100142b0e180046eebcc,
                0x4675cecb8e80120001428a1800707a27572fc4fb2e080000,
                0xa030c001ee955b46cc2816bd008b0004e0f25904952dc194])))))))

/-- Kernel-checked Algorithm 1 certificate for `962 ≤ b ≤ 1025`. -/
theorem certChunk_015_ok : ∃ node : CertNode, verifyNode node 962 1025 = true :=
  ⟨certChunk_015, by decide⟩

end Papers.arxiv_2406_06191
