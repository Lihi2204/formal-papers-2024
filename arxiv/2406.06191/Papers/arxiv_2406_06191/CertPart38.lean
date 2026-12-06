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
# Algorithm 1 Kernel-Checked Certificate Part 38 (`9730 ≤ b ≤ 10000`)

Kernel-verified (`by decide`, zero `native_decide`) Algorithm 1 range-search certificates for
`9730 ≤ b ≤ 10000`.
-/

@[expose] public section

namespace Papers.arxiv_2406_06191

private def certChunk_152 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 9730 (packHex 0 [
                0x20,
                0x2511cd5112206876040007322010002472adbfbaf150b14]))
              (.leaf 9731 (packHex 0 [
                0xa00000000007681bf8d3ac7f374927,
                0xcc530a22cc3b1037fe50e10000000000000003e2ec90fbd0,
                0xbbd73a53654097002a580c0c00e39fd44ec1f8aac9e00010,
                0x4040001805e008f5831a3a01050002993a4fa339a0acaa])))
            (.node
              (.leaf 9732 (packHex 0 [
                0x8000000000010ccd95efb0c2,
                0x7e4e8bfa4f888c1105c109d323810007c452d0089e5c78d6]))
              (.leaf 9733 0x758f302e31ac63446)))
          (.node
            (.node
              (.leaf 9734 0x34eab98499e217092)
              (.leaf 9735 (packHex 0 [
                0x1c0000000000008dab96a979fea9bde180e46c4,
                0xc85ee04dbd01c300000000000000057228615635df788e4a,
                0xb181a70094211829110bcc909838dbe333e00760011a4142,
                0x24a98d2d51f8bb803e00010c86100058f8cf37e8fcfc6f,
                0x282080019ee175879107d1f3c087000464179dcdaacbf3a4])))
            (.node
              (.leaf 9736 (packHex 0 [
                0x80000000000001,
                0xea57b04d5868d429acfe7e1d02038146630e0c42a89346a,
                0xdfe21b05b8003c8009420a0800298b17fafdbbf4f7d80002,
                0x18304000dbeba297ff05a93b008400043e20d1252e02c818]))
              (.leaf 9737 (packHex 0 [
                0x139372,
                0xce3d586f5ee8cf6014e003f5c2810003c28eb3acbe44913e])))))
        (.node
          (.node
            (.node
              (.leaf 9738 0x32f4ef6209d38ad94)
              (.leaf 9739 0x4c6802c924725d362))
            (.node
              (.leaf 9740 (packHex 0 [
                0x200000000000000bc33c8e,
                0xaa13d59d993f583042e01b6263020002e1ff24b9beb6bb82]))
              (.leaf 9741 0x1000369c43260937b1e0e)))
          (.node
            (.node
              (.leaf 9742 (packHex 0 [
                0x40000000000000265cf2028b2e1f43c1918560ad40542,
                0x68602000789c8a60b74edc2d41020017cd33dcba1d6e0bb0]))
              (.leaf 9743 0x40c72a633b16b9f8e))
            (.node
              (.leaf 9744 (packHex 0 [
                0x60000000000000300c8169bdac890,
                0x1cd3924e1a41bd80fff90e080186347e8813db040cb80013,
                0x344040011e1e74e4f1e605b9c08300196b2a3024dfdfdbca]))
              (.leaf 9745 (packHex 0 [
                0x20,
                0x28ccdcbd51f9781ea40005d620100026bcf2fdd0b5e2074]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 9746 (packHex 0 [
                0x80000000000230d714532997,
                0x4e37a2052b68f717261d9e264010003c075b76a4154ea3a]))
              (.leaf 9747 (packHex 0 [
                0x400000000000000eff172a74bc5efcdd7cff6086c0376,
                0x86020003f0afce2bd357eaf81020003ec8f360b65744fb6])))
            (.node
              (.leaf 9748 0x22f0e5c248642c6c0)
              (.leaf 9749 0x4000653a967636f751bf6)))
          (.node
            (.node
              (.leaf 9750 (packHex 0 [
                0x20,
                0xeb6502bece7a7988c0003e6181002f9315db9e3b97db06]))
              (.leaf 9751 (packHex 0 [
                0x80000000000512cb2c775c1d,
                0xc63b06f4f8b790518fc21a47e401000a37dd10fc5961232e])))
            (.node
              (.leaf 9752 (packHex 0 [
                0x60000000000007005b9b661b968f5,
                0x15586d9e23c2b30214280e08009a479a3cc72535c108001f,
                0x48402000547dab5ba083c0a08083000738f61e6cd9c1d602]))
              (.leaf 9753 0x29d0cdc4f776aad7e))))
        (.node
          (.node
            (.node
              (.leaf 9754 0x2786fc26120f21c0c)
              (.leaf 9755 (packHex 0 [
                0x1e6963,
                0x12d2a72ec3c2304021400893a281000c3884112cb09e5c0e])))
            (.node
              (.leaf 9756 0x10002153e0d859ea7d7aa)
              (.leaf 9757 (packHex 0 [
                0xc00000000000003698aa551840d1f1af152760ac40537,
                0xb0608000d44d8074528e90ab4107000afeafe6b52c3b8dda]))))
          (.node
            (.node
              (.leaf 9758 (packHex 0 [
                0x3000000000014c0868c4815248c636c3e,
                0x404b20c325c4427e48041d0ccdb6de089621773801fc0050,
                0x205020020c6fd986d81cc2ddc103000241272690657430b8]))
              (.leaf 9759 0x1845b0ac2cd2071f8e))
            (.node
              (.leaf 9760 (packHex 0 [
                0x1000000000005d72d9c3e8dd4,
                0x91ff4021a8618e514d418d7b2402001571cb92cf0f82b39c]))
              (.leaf 9761 0x4e8e5640f2fe119d8))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 9762 0x2e167a8abf339bfea)
              (.leaf 9763 (packHex 0 [
                0x8000000000000b2e17dbefff,
                0xd1dd87e177b088e0ab60833343810008bbbc35b6b0d0b212])))
            (.node
              (.leaf 9764 0x100319433e5c44b2343d0)
              (.leaf 9765 (packHex 0 [
                0x600000,
                0xcc3e3c015d60b196957fb5f0ce0db407cca47080,
                0x162767458ebaed0bedc0000ea18700021e428d4d08fa082a]))))
          (.node
            (.node
              (.leaf 9766 (packHex 0 [
                0x8000000000000abbfdf9fce2,
                0xbea36138614586406860396f6381000242500ef6fb02423a]))
              (.leaf 9767 0x2472a6e8865e34ec6))
            (.node
              (.leaf 9768 (packHex 0 [
                0x180000000000,
                0x298c31ae8524ed91a25bee343783ce0252321c28000000,
                0x2b53f7d242559a44a1c2b80ec003822142005a0c,
                0xf724d940a792290002a68810005eabb76d677f63c1400002,
                0x3080012415fc5e50afc7d9008600020c134a9c73ef5e22]))
              (.leaf 9769 0x3384a3e5500f72572))))
        (.node
          (.node
            (.node
              (.leaf 9770 (packHex 0 [
                0x40,
                0x316dd32b14e6aecf9c0006c22030004055cb3a335dd83aa]))
              (.leaf 9771 0x1b1ab26cd62f5dcbec))
            (.node
              (.leaf 9772 0x100035d0ed9fb3f408038)
              (.leaf 9773 (packHex 0 [
                0x40,
                0x12c2bec328d400e4b7c000e6c2030008f931e3a8272a3636]))))
          (.node
            (.node
              (.leaf 9774 (packHex 0 [
                0x200000,
                0x191332fa2059efc441039ffd10813600de0547020,
                0x531db0197e65ec16f4000138182000727adc50d912bee92]))
              (.leaf 9775 (packHex 0 [
                0x12a5e4,
                0x3c031a2143e447c01240032a42810002c19bb4197be7c20a])))
            (.node
              (.leaf 9776 (packHex 0 [
                0x20,
                0x1bd5aacef2e3dfcaa400052220100028461e50406aa855c]))
              (.leaf 9777 0x615a849bbca1393f2)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 9778 (packHex 0 [
                0x100000000000000fc96b4d2a3,
                0x71cc1c7a305d86c074c0453523820004cebe0c8fa232c322]))
              (.leaf 9779 (packHex 0 [
                0x180000000000,
                0x3b70964984c674b0024dd3c044f0632053a321c28000000,
                0x7443e650130745e6444518163006e6b1820161e6,
                0x2a3386515b24e00048e080c00a9da8b76edeabcc6300003,
                0x306000461542a8337a25f140860019bd08eb1cf9b3c812])))
            (.node
              (.leaf 9780 (packHex 0 [
                0x10d5d9,
                0x8fabd1d2dd3a43200e400217428100098383d7f300dc610e]))
              (.leaf 9781 0x5c6129cc87f5310d2)))
          (.node
            (.node
              (.leaf 9782 (packHex 0 [
                0xc0000000000000024357f6e851,
                0xd255d7e4f640af8036628c080058f82f91d7e13d80480006,
                0xd430400010acc90a01f310b4c0830002bb30419b0ef82d70]))
              (.leaf 9783 (packHex 0 [
                0x180000000000,
                0xbda43703138553c4cfc3f371c5e07e207cfb81c28000000,
                0x1ea9c4cd3f34dd4fdddbe981b2009a5118200c5e3,
                0xcf434a218f3c020005f4080c02cfe11c26735eb4cee00003,
                0xac3060014b3cef901ed95933c106000342f131bda6827126])))
            (.node
              (.leaf 9784 0x35d822cf6cf0444b8)
              (.leaf 9785 (packHex 0 [
                0x21,
                0x41b902e7cc31df6fe780011f220100050dfb58c206bfc156])))))
        (.node
          (.node
            (.node
              (.leaf 9786 (packHex 0 [
                0x20,
                0x2b1724c6684bf22b314000db82010002c579d122b754905a]))
              (.leaf 9787 0x2a6a3941ef1692b6c))
            (.node
              (.leaf 9788 0x100346b067322ee6a398a)
              (.leaf 9789 (packHex 0 [
                0x600000,
                0x43037fea2fb5b7c0e766a1359b21433544656a88060,
                0x6a5ca26dfb9d1877c80002c0186000818b81aa282de6a50]))))
          (.node
            (.node
              (.leaf 9790 (packHex 0 [
                0xc0000000007ef86,
                0x5a45d06e5525529ed5a58e47c71f0a76e790140000000000,
                0x10c94a4c2cebe25d7793488c16300af690c10aa083b435,
                0xf1ab05874b8045000b7c0a0c006f3d5b73406fd879080006,
                0x430600190f99f46603e2eedc1060004a74bf10f8e22e20a]))
              (.leaf 9791 0x951c12873bb929c8e))
            (.node
              (.leaf 9792 (packHex 0 [
                0xa0000000000008de95038f4eee13f1,
                0xf762ade19c1b200f51d0e1000000000000000042b594a67c,
                0xcd62312e1cc051000f028a0c003475630f82137e4c000007,
                0x58306002def915a350731d85810500030ac1b8f122ee5a3e]))
              (.leaf 9793 0xcad593b4e638957c2))))))

/-- Kernel-checked Algorithm 1 certificate for `9730 ≤ b ≤ 9793`. -/
theorem certChunk_152_ok : ∃ node : CertNode, verifyNode node 9730 9793 = true :=
  ⟨certChunk_152, by decide⟩

private def certChunk_153 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 9794 0x5f897c7ecea6f358e)
              (.leaf 9795 (packHex 0 [
                0xa0000000000017f7f62058eacb791a,
                0x1ccb47e22428b01e1e20e10000000000000000d4bb483747,
                0xba22aa916640700019c70a0c00eeaa826aaa4e7ffa40000b,
                0x840600067c2b4d18eed3d474105000501b62d9b7b0f9aca])))
            (.node
              (.leaf 9796 0x739c5676a7e52bf24)
              (.leaf 9797 (packHex 0 [
                0x2400000000000014d38064f6cad,
                0x23c509763f418580ccc80c1800e8a89d65b595ba60780010,
                0x8c40c0040b7b0b6bb5581bb7c08b00224de2b90758fd6de0]))))
          (.node
            (.node
              (.leaf 9798 (packHex 0 [
                0xa000000000017bd29d344b134b6a38,
                0x9d3b36e38451705fa33101000000000000000b0b95baa9d1,
                0xd0506d45edc0c38040f78c0c01766a4478e0160bc8a00016,
                0x104060069496bafdbce51a37c10500027658106af563bf52]))
              (.leaf 9799 (packHex 0 [
                0x20,
                0x49708d545881eb170361a3821d00df1f181,
                0x80f077b00fa9a25e21990004230808001e1232db0db87abb,
                0xd0204000240b3ecf368b8c4bc08400034cdd66c3bf3b8772])))
            (.node
              (.leaf 9800 (packHex 0 [
                0x24000000000049df324260e1,
                0xc55be9871e75c740a9b0ccd162040000000000000a92c2e,
                0x2184288d14fa95f4386d075c046484387000000000000000,
                0xe63d480e1f21610598fb1028e00c0ee3061473d9ad60383f,
                0xf95c7200e200211a2850005843015d855c3802a0002d6102,
                0x8033b566afd2d4384bff00003e0614001a565537be02c0cf,
                0x2820a000826f263c0f052e18c08900024413ccd6bce94902]))
              (.leaf 9801 0))))
        (.node
          (.node
            (.node
              (.leaf 9802 (packHex 0 [
                0x100000000000003,
                0xed406b6bf0d9c2fe2dc61821b41d78119288e185f92e7683,
                0x8ea53749fb80388008468a14006beb1184135d78a5f80001,
                0xf030a000f3e88f5c839ee7c10089000bafcd37974643eafe]))
              (.leaf 9803 (packHex 0 [
                0xa0000000000a24f0c1d455c6a4eff1,
                0x6da6b264b47a30bc0b79010000000000000006101589d7d0,
                0x1035852561c10e806f950c0c08fd21cbcee38ab8cd700021,
                0x1840400056dcbe7c8f65b060810500064d2ade9e8deb6e3a])))
            (.node
              (.leaf 9804 (packHex 0 [
                0xa00000000000ebcddaad898c10668a,
                0xb476ab638451705fad310100000000000000098413914b43,
                0x771fc0fda4c0c38040fc8c0c007500ab03b770fc42880016,
                0x10404000dd9dd91207e81129c10500028cff6d7caeaa0e52]))
              (.leaf 9805 (packHex 0 [
                0xc0,
                0x280fae3255127c76dd400084620a0002bc5ac858b27e059c]))))
          (.node
            (.node
              (.leaf 9806 0x2c6f3dce950b45f0a)
              (.leaf 9807 (packHex 0 [
                0xa00000000000047e3bf32a1c78bb91,
                0xbedf3de22428b81e2470e1000000000000000050b36a91ac,
                0xc1c83e16b4c0700019cb0a0c001deee1731e8abb67b8000b,
                0x840600216cca1b763f0c960010500062ee92fbb18755df2])))
            (.node
              (.leaf 9808 0x3ed1de1f7ab1bb524)
              (.leaf 9809 (packHex 0 [
                0x800000000003430705fc7c25,
                0x29e0052ef05590c19e823b94240100074648e37faed346e2]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 9810 (packHex 0 [
                0xa0000000000002,
                0x4e350ed0d7df23f4f30595e19c1b280f56a0e10e417b7b7f,
                0xa1863aeccd8051000f060a0c01a6a72c707bf25400900007,
                0x58306000671a845c5077bb2241050003b0e139eb141605a2]))
              (.leaf 9811 0xe498c88792c02d7d0))
            (.node
              (.leaf 9812 (packHex 0 [
                0xc0000000000f760,
                0xe403a7ed4b5b3a0646a58647c7210a7beb90140000000000,
                0xf6fa08804f021638c97210c16380afac8c10c44a82e93,
                0xa70d28636a8045000b7f8a0c00101113a4a6b7c5ff880006,
                0x4306000bc0323c7e1e8ea7481060022791b2f5e78bc6cfc]))
              (.leaf 9813 (packHex 0 [
                0x600000,
                0x15ee45d8da5bbdc97423e778df2143364467b708060,
                0x3562d074f40faeac740002c2186000cb40598b5813ed6bc]))))
          (.node
            (.node
              (.leaf 9814 0x254332e3839a8559e)
              (.leaf 9815 (packHex 0 [
                0x20,
                0x31fda65dc55bf5097c0006822010003903aa5d41638e286])))
            (.node
              (.leaf 9816 (packHex 0 [
                0x400000000000001e6a29d6683da0921b7b04e08e003c7,
                0xac602000dcb6075b975c5745c10200044aaa8eca6058340a]))
              (.leaf 9817 0x8cb0e3c92d0e16ba2))))
        (.node
          (.node
            (.node
              (.leaf 9818 0x100028e9c45f07b7d455e)
              (.leaf 9819 (packHex 0 [
                0x180000000000,
                0x6a54b0788b7195250330bbed45e07e607d5d91c28000000,
                0x80a54ba6ff29c15e64f35681b2009ab218203e045,
                0x3ed9bace8a104b0005f7080c0081b3cfaa40e2f14da00003,
                0xac3060004f1299795b2bc401c106000366407ce00ccb0d4e])))
            (.node
              (.leaf 9820 (packHex 0 [
                0x20,
                0xac765718be72cd6ffc0005ec2010002f11397dcf77134b8]))
              (.leaf 9821 (packHex 0 [
                0x18000000000238d0c38ea1f5a,
                0xe83c4661ee593e20f43558ac403009d417f7b81d38d1e72]))))
          (.node
            (.node
              (.leaf 9822 (packHex 0 [
                0x800000000000423846d9ba10,
                0xfb77555096eb8aa0dc40c74bc381000253ce02f5dadec822]))
              (.leaf 9823 (packHex 0 [
                0x180000000000,
                0x1e44c60a7408e0993def7d06c4f0636053f361c28000000,
                0xd42578b513cdae114e0cb8163006ec0182011c94,
                0xbc0a363da2e75c000490880c00def95990b1b22f82700003,
                0x306001d0592a919d4810b500860003ef3d2eb18866cc20])))
            (.node
              (.leaf 9824 0x10004fe522121a54cb95e)
              (.leaf 9825 0x32f5c0ef64b1e66f622))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 9826 0x7afd2fd59d202ab6c)
              (.leaf 9827 (packHex 0 [
                0x1000000000000000d34256,
                0x96f05ed3492d8a3031201066c301000e68c80a0c6f470a96])))
            (.node
              (.leaf 9828 (packHex 0 [
                0x200000,
                0x32a146a72b0e27beeab29d1310a136c0df0ac7020,
                0x523e45ef0027fabc8400013a18200025fbc28ba445c540e]))
              (.leaf 9829 (packHex 0 [
                0x40,
                0x14891e8a70f32defc84000bf620300035f72407c5cd80afa]))))
          (.node
            (.node
              (.leaf 9830 (packHex 0 [
                0x300000000009466f9800e407cc3acd015,
                0xb72b2483a605729e480465ed611a7c2bcb90a7b40230005e,
                0x5c502000e48d09a3a6893bf781030006d2ddaa249aff0afc]))
              (.leaf 9831 (packHex 0 [
                0x200000,
                0x8dcea44a7b27fbe0535f5f4f31f82f703db4588020,
                0x1f5bc758e3024c89400029418200032cf75959fd5ea39e])))
            (.node
              (.leaf 9832 0x10004cde29826787b7c00)
              (.leaf 9833 (packHex 0 [
                0x400000,
                0x26c393fe9cbce564b79a88b72322635bc4bf3248040,
                0x2453a3e7c8f334bb280002dc1840002a68196796e5cff22])))))
        (.node
          (.node
            (.node
              (.leaf 9834 (packHex 0 [
                0xe000000000082fd,
                0x7e6ee25d1eeeb36369a9a64d07df8c5e1190180000000000,
                0x3786c8db88277bc96e46c2b43803d202558a1c28000000,
                0x14d3acfee77609ccb0c8980ed003863142002c7b,
                0x18e4aef54ff7a90002a9080c005d95f9b3a78df53a780002,
                0x306000ca7e904b89ea1ef7c087000cdbbd03fbf6332bb6]))
              (.leaf 9835 (packHex 0 [
                0x80000000000003,
                0x7ff7e4d7a9978f8a2a169fa1bc1e30125110e0c52c875d32,
                0x6c5afd661380398008890a08006f2fe053029336d9080001,
                0xfc304000ab1af97bcdf0841e4084008ad4af8fc9f25b5efc])))
            (.node
              (.leaf 9836 (packHex 0 [
                0x40,
                0x1d9aee7f7cd36dbf054000aaa20300031c271c89c61a729c]))
              (.leaf 9837 (packHex 0 [
                0x600000,
                0x9affeb6ca235c35dd7a20b70d00dc407d8e87080,
                0x4ad293ed0c9730bd940000ea1870002bc85084b023c2796]))))
          (.node
            (.node
              (.leaf 9838 0x6b37019bf17c0ad12)
              (.leaf 9839 0x20e8bcc63d69e4dae))
            (.node
              (.leaf 9840 (packHex 0 [
                0x8000000000000d,
                0x9a4b3e8a2bf8fb6ed207622342a38200230e0c5ccc11c29,
                0xb2ef508928804a000cf90a08001c6137b1d2e591eda00002,
                0xa030400092b8aef41fc3603a80840096a4fdccd2095aefe6]))
              (.leaf 9841 (packHex 0 [
                0x10000000000000018a8b8f,
                0x879df11067efb02f200f44a30100034ea4f1d9a067237e]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 9842 (packHex 0 [
                0x6000000000003a4f39b64ee1da55a,
                0x27c610e22f03f003e5c30e080d786b10f12df93fbe18002f,
                0x8c4020007fb88033ec33f4c5c1030002359db719e73adf56]))
              (.leaf 9843 (packHex 0 [
                0x20,
                0x37e7105fd1c7b8dfd000043c181000247417abd30dff674])))
            (.node
              (.leaf 9844 0x680ee786171c7c443a)
              (.leaf 9845 (packHex 0 [
                0xc00000000000005f39f75e8560b3f38a426be0ad00541,
                0xb8608000e259cd4c7775df10c1070004197a7c994e711296]))))
          (.node
            (.node
              (.leaf 9846 (packHex 0 [
                0x1000000000000001a5d413,
                0x2d48a74c890a129031201059430100041a79596d6b4718b6]))
              (.leaf 9847 (packHex 0 [
                0x8000000000024a780e350723ae776c,
                0x65fb52e3bc58586d947900c000000000000001977cc68986,
                0x3e5b0fdc0840818020a70a08005679443039060274980004,
                0xdc3040003b48a0275f3e78aac084003c7d9ca15985f14d5a])))
            (.node
              (.leaf 9848 (packHex 0 [
                0x20,
                0x5d0705812c1fabee2c0009fe201001c45d01b1e245b6a4e]))
              (.leaf 9849 (packHex 0 [
                0x20,
                0xc77f8b7235b1f1256000089a201001ae3a5660f33596eb2])))))
        (.node
          (.node
            (.node
              (.leaf 9850 (packHex 0 [
                0x10000000000000319ad404,
                0xc3cc5a8ef49cbcb05a402d10830100044ce1d246a134cd5a]))
              (.leaf 9851 0x406491eb6f67cece68))
            (.node
              (.leaf 9852 (packHex 0 [
                0x40,
                0x32892b0aae9a5aaa540000d70203000231369db60ffe35de]))
              (.leaf 9853 0xa123fd3f577473a92)))
          (.node
            (.node
              (.leaf 9854 (packHex 0 [
                0x100000000000000127f1be,
                0xd14afcaf614ecd1025600a6803010161d23080a9df3b584c]))
              (.leaf 9855 (packHex 0 [
                0x4000000000000003c40e4eb86e65430a3501e0878037e,
                0x34602000427878b899652feac1020003156ad0d6d55b6948])))
            (.node
              (.leaf 9856 (packHex 0 [
                0x400000,
                0xfc0d1a98a2849a0d4421a870e40fbc09cd787040,
                0x1e5de6475b28947994000106184000655c8e015ff0cd6ba]))
              (.leaf 9857 0x33d1a00b8ac7bc872))))))

/-- Kernel-checked Algorithm 1 certificate for `9794 ≤ b ≤ 9857`. -/
theorem certChunk_153_ok : ∃ node : CertNode, verifyNode node 9794 9857 = true :=
  ⟨certChunk_153, by decide⟩

private def certChunk_154 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 9858 (packHex 0 [
                0x20,
                0xc77b7cb7e9099f52f800095c20100069f75a6987c5325f2]))
              (.leaf 9859 0xb59e26065e3e77908))
            (.node
              (.leaf 9860 (packHex 0 [
                0x400000,
                0xa4b8ec94efd27c04b361a43712c16fc1270d87040,
                0x92d4d4d17c7d2e5e100001681840002d52790497764f38e]))
              (.leaf 9861 0x200123dc587514f0cbc62)))
          (.node
            (.node
              (.leaf 9862 0x394496becd88a9292)
              (.leaf 9863 (packHex 0 [
                0x600000000000009a11475884d716f,
                0x2aa403b61c41ee0130420e0802ef29cc1f5bd63f8ea00015,
                0x8840200086acce9156e89b6f40830002b8a67cef2948f052])))
            (.node
              (.leaf 9864 (packHex 0 [
                0x3000000000006eabac5403f94466c104a,
                0x27131d42ae8342ea88041ef5aab95f134d52a13801c80043,
                0x4502000e6fcc6c4c8145ea2c10300093d8b5ea498512a5e]))
              (.leaf 9865 0x488058f605e82da84))))
        (.node
          (.node
            (.node
              (.leaf 9866 0x1001535e91f6ab9c57a7a)
              (.leaf 9867 (packHex 0 [
                0x1c000000000003d54f7ef227ddd9489085bfec4,
                0xd05fa04ecad1c30000000000000015d3ea3071a10ea6fa12,
                0x481aa0095cd1828ca57af43cbec2337af100760011cd142,
                0x844755b9f5c7fce2b00010e8610007bbe75b778ce08d5,
                0xd020800006e0e4a92d395e1700870002401795a60e6162be])))
            (.node
              (.leaf 9868 (packHex 0 [
                0x400000,
                0x213dd49dc65e51994bfb17a50ea10440a5c747040,
                0x3bac154a9f485c98800010e184000259c55e2e0e14995c]))
              (.leaf 9869 (packHex 0 [
                0x600000,
                0x2a69f7afb7279dc84a1a3a2d5f232374c4fa9488060,
                0x38a659c7b228f261000002ee18600082fc65e4b33b379a4]))))
          (.node
            (.node
              (.leaf 9870 (packHex 0 [
                0x60000000000011346f11caefa09a9,
                0x8259374a2c83a70370bb0e0802a85e27553d35a3f9d0002b,
                0xc04020015551a9176c34bdac81030002ad5dbf64c801e604]))
              (.leaf 9871 (packHex 0 [
                0x3000000000006222c67b62bfc5f4fb5a8,
                0xff83196233c2597ec70404e17c28042ed32aa61401900035,
                0xd8502000a7023d60f5fad28b410300046b642c16adafa7ae])))
            (.node
              (.leaf 9872 (packHex 0 [
                0x10000000000000002b3115,
                0xbc17029f61381470246009f343010004637446a3d391e262]))
              (.leaf 9873 0x1a08babfc43de97136)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 9874 0x8b39e52e16479a400)
              (.leaf 9875 (packHex 0 [
                0x20,
                0x10a05a899b4d57fa404000c7e2010003459f33bf594efaaa])))
            (.node
              (.leaf 9876 0x3d2c6fbed726291c10)
              (.leaf 9877 0x200093f68c7989929df4e)))
          (.node
            (.node
              (.leaf 9878 (packHex 0 [
                0x400,
                0xd4ff98aed8e98273dc874260c20065b0c6020,
                0x137fa91304053b3b2c0000d41820009ca7ad85a74863d3e]))
              (.leaf 9879 (packHex 0 [
                0x80000000000007ffdbecda90,
                0x8d391812507f88009460673c838100110cdab1044acf0996])))
            (.node
              (.leaf 9880 (packHex 0 [
                0x6000000000003209f722734fdced7,
                0xbccb75462f83ff03feef0e081314248e10cbadf34df80030,
                0x544020016ba68154e06d5cb141030002703201c7fb2c4712]))
              (.leaf 9881 0x10017639055b4a5f596fe))))
        (.node
          (.node
            (.node
              (.leaf 9882 (packHex 0 [
                0x8000000000388de081241ad7337162,
                0xe19eb64c07bd8c05e0100c000000000000005129986a0b6,
                0x351a549b0ac0a68031ca8c080005ba0c3fca7ef6a4680006,
                0x70304000b253913c5558a85f008400136f33f3c2b1b82552]))
              (.leaf 9883 0xaf4dbe566b88ef4ba))
            (.node
              (.leaf 9884 (packHex 0 [
                0x10000000000001e856d012aa0,
                0x76d3b0c5c82c88c0a7007da1c382000a29b741b14a497bec]))
              (.leaf 9885 0x20002d194f2ddee9a46b0)))
          (.node
            (.node
              (.leaf 9886 (packHex 0 [
                0xc0000000000001503f1d3a132c,
                0xbb83696d04c18500cc398c08001ae83872891533b3980010,
                0x8040200017a8ad88d47464594083000328ba1c303ea862dc]))
              (.leaf 9887 (packHex 0 [
                0x800000000003704bc0f78f2c,
                0x98d459a0f3e28e514de18ea6c4010036d9eca19437560ade])))
            (.node
              (.leaf 9888 (packHex 0 [
                0x8000000000000014b4f3281a1066a9a1e3f7e08a4039e,
                0xd46040028acd658b78172a1e4104000252d7453723805ae4]))
              (.leaf 9889 0x77b657aa10fab46fc))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 9890 (packHex 0 [
                0x400,
                0x66bb79571effe3ab6c48ab20bd8061bb46020,
                0x45234dbfd092ac9340000ce182001412cb43ee592d5406]))
              (.leaf 9891 (packHex 0 [
                0x20,
                0xb260bc84dc9f6451b8000c682010002172d2524daa018c2])))
            (.node
              (.leaf 9892 0x465c5f4717604d4f6)
              (.leaf 9893 0x3000cbc8f041a5be211ea)))
          (.node
            (.node
              (.leaf 9894 (packHex 0 [
                0x1000000000000000638b52,
                0x9142fb9f2d0983301d2006dec28100024c249c14e7ff130c]))
              (.leaf 9895 (packHex 0 [
                0x6000000000001cf72339bea21aec6,
                0x8dbd9eb625c2e8825a4c0e080a60b7f3fff18401a4380021,
                0xf4402003ca967d9b85d63414408300022cf4c029f3b0a52e])))
            (.node
              (.leaf 9896 0x10006bd44d02f329793e4)
              (.leaf 9897 (packHex 0 [
                0x200000,
                0x2268a01c78a76f5e25bb0afe7186215c224c907020,
                0xc3a073d486fc40c500001ec1820003a5d99f2dd278ed12])))))
        (.node
          (.node
            (.node
              (.leaf 9898 0x660b8b803518ee33a)
              (.leaf 9899 (packHex 0 [
                0x8000000000001a90dc347f44,
                0xf34211a473e489c0c380a3722381001924826bffc576766c])))
            (.node
              (.leaf 9900 (packHex 0 [
                0x200000000000d2b0368e1aebb1cdb2408a1e147,
                0x90b3e0e1c7a20380000000000004a70a5155dbb00bbaf4f1,
                0xa886706ca03d638386000000000000000542872d7ddca04b,
                0x17265b020c00858628501f26d9c005f8a7fe4b2000913102,
                0x28d16d263cece5196900009d86100017a81715c4dea40e,
                0x1820800260bd76f3bae8ab9fc0880002d0060b5e378c594e]))
              (.leaf 9901 0x3d5229786faba30e8)))
          (.node
            (.node
              (.leaf 9902 (packHex 0 [
                0x20,
                0xe1d01c02c6c6ac8200004fe201021ce456fc61b33d9fb4]))
              (.leaf 9903 0x2785e90154d510fdc))
            (.node
              (.leaf 9904 0x98c2dcf3a320c1c28)
              (.leaf 9905 (packHex 0 [
                0x6000000000005b3c471b7a82264b2,
                0x3fe173ce29434802e0638e0809ecce42734e210af6380026,
                0xd040200199abe36f364f23dd80830013c7ad5b69062cedde]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 9906 (packHex 0 [
                0x1000000000000000218baf,
                0x1713bad4924700701de00723c28100038758a5c7ce8b0982]))
              (.leaf 9907 0x37bc45832beaeef84))
            (.node
              (.leaf 9908 (packHex 0 [
                0x2000000000000005983066,
                0xc6f8e3600ab172703ac0160d63020005b87eb1c23afe7672]))
              (.leaf 9909 (packHex 0 [
                0x400000000000000058ecf7e67e9449eb7d9be03b000e0,
                0x905020001d3feecb778159e481020002ea4246716b277b22]))))
          (.node
            (.node
              (.leaf 9910 0x3ad7988caa233f744)
              (.leaf 9911 (packHex 0 [
                0x6000000000002124ebc5761e95133,
                0x9e588eee2c039c035f118e083056b150bf2cb57574c8002b,
                0x24402000313e44d16362ba8141030003c320b6123f87bd28])))
            (.node
              (.leaf 9912 (packHex 0 [
                0x8000000000000d,
                0xce0f6343e066081619ff8da21c27e01d1f40e0c93c0bf453,
                0xf824bb45e10047000c150a08002199453ef44edda6800002,
                0x8030400054458ae35023c085c08400021d483b5c0b1064c0]))
              (.leaf 9913 0x85e026b8ff16b69a6))))
        (.node
          (.node
            (.node
              (.leaf 9914 0x2a1d90d1ee7a1b084)
              (.leaf 9915 (packHex 0 [
                0x20,
                0xc027be01903565ae260000ef220100091c107abe067e4802])))
            (.node
              (.leaf 9916 0x50a0aee71a3bb50ba)
              (.leaf 9917 (packHex 0 [
                0x30000000000071da09af77802614cd700,
                0xcd5d1e62d1838af7c804216cb8259efc087fd6f401d80046,
                0xcc50200141aaf288975a49c1c1030002d64270da773d10dc]))))
          (.node
            (.node
              (.leaf 9918 (packHex 0 [
                0x4779d867bbb2c5ca6c31c02b80087,
                0x60502000c6e67dd6155d7fda8102000466f1ee998dad328e]))
              (.leaf 9919 0x15798bc6ab475aeb96))
            (.node
              (.leaf 9920 (packHex 0 [
                0x10000000000164c9eba09beb32b755e,
                0x74f702e4e480b8cd2a09018000000000000003206e50f4d1,
                0xf6bddc3daac0ab80343f0c10006620caba4ed9b648300006,
                0xa4308004e8bf48c27c5ad1bf408800095426e63e4d9eac4e]))
              (.leaf 9921 0x6fec6c596de65b5e6))))))

/-- Kernel-checked Algorithm 1 certificate for `9858 ≤ b ≤ 9921`. -/
theorem certChunk_154_ok : ∃ node : CertNode, verifyNode node 9858 9921 = true :=
  ⟨certChunk_154, by decide⟩

private def certChunk_155 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 9922 (packHex 0 [
                0x20,
                0x13cc291576598978344000d022010003c876f3631496ede4]))
              (.leaf 9923 0x31401f29afa44a80c))
            (.node
              (.leaf 9924 0x645560a7016a16b94)
              (.leaf 9925 0x10004a9453af39b1a25fc)))
          (.node
            (.node
              (.leaf 9926 (packHex 0 [
                0x40000000000000008a9b683d31837858600ce046c012f,
                0x38502000381e108f38bb7f7c01020006daddd84ae4f3f306]))
              (.leaf 9927 0x290feb703594abe7a))
            (.node
              (.leaf 9928 (packHex 0 [
                0x8000000000000000551a2ee9d30e2aabdd69e034c00ba,
                0xec50600117adea26fa6b9fdd010500026b48586e1c638d7a]))
              (.leaf 9929 0x240c81491b2c254b76))))
        (.node
          (.node
            (.node
              (.leaf 9930 (packHex 0 [
                0x200000,
                0xbf38ce1d496d0f93371b83fbb1da2b8c3581508020,
                0xffd4f194ca6abc9b0000266182000359379d403c021e32]))
              (.leaf 9931 0x51f35df1e7235eb2e))
            (.node
              (.leaf 9932 (packHex 0 [
                0x20,
                0xd5b365f3d2840b09f15a6f82c5015dc7181,
                0x85bac09a0e0fa3ace9590005cb0808004f983b23286b8f2e,
                0x502040006d26b54eb1484c650084000af4005681dd344e7e]))
              (.leaf 9933 (packHex 0 [
                0xc00000000000000027fd12f4ef13aad20c90602e80096,
                0xa4508000ad508d0e6ceb5c5f010800036b0e7568b0ecbe72]))))
          (.node
            (.node
              (.leaf 9934 0x39210beba522b47d2)
              (.leaf 9935 (packHex 0 [
                0x15ce53,
                0x40a77efcbad588601b00060b028100bdb885a7b344f05232])))
            (.node
              (.leaf 9936 (packHex 0 [
                0xa00000000003577ca2d9011399f103,
                0x555c8b23fc60c87f86690100000000000000145a88c1b31f,
                0xecc75b45b40e08051bf0c0c02b1cb6c225bfd49ced8001a,
                0x304040037ac09ac8eaadc5d541050006ecdd4d726465dfbe]))
              (.leaf 9937 0x3a914186fafb1c25e)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 9938 (packHex 0 [
                0x21ba5f,
                0x51ba234232ac2a20112002d3428300062c4600e8f5626c6a]))
              (.leaf 9939 (packHex 0 [
                0x400000000000005e783f90919a5ae7eb9dbba0a5c04e4,
                0x686020008fa78750748e288e01020003cd79a499ff82a160])))
            (.node
              (.leaf 9940 (packHex 0 [
                0x12e0e1,
                0x252a605aa6410460154004122281000312c459ec2f7f4d92]))
              (.leaf 9941 0x1000391af228113dc9f08)))
          (.node
            (.node
              (.leaf 9942 (packHex 0 [
                0x1134dc,
                0xd5e6acf345354f20112002d662810018ff28b55729b28746]))
              (.leaf 9943 0x2944d3232c672e782))
            (.node
              (.leaf 9944 (packHex 0 [
                0x300000000000639eba7122db0d750cd1d,
                0x313320c3258441cc0804ecd39f9c4f189bcf33d401fc0050,
                0x50200139fa5d431cbaa3ef41030002b57463ece93511a4]))
              (.leaf 9945 (packHex 0 [
                0x200000,
                0x1b3376a97f0d290f2abb24d310e13d40e6d8c7020,
                0x2b343ac00c20b2848400013e1820015bcb89e5bbb52760a])))))
        (.node
          (.node
            (.node
              (.leaf 9946 0x3b911a058992113b2)
              (.leaf 9947 (packHex 0 [
                0x10fb96,
                0x9232443c142eae012c0035102810004ea908dccbe90530e])))
            (.node
              (.leaf 9948 (packHex 0 [
                0x1059c0,
                0x4c581e5263a3f8800ce001c4e2810021dc6e5352796b1160]))
              (.leaf 9949 0x20166a518c1b20576)))
          (.node
            (.node
              (.leaf 9950 (packHex 0 [
                0x1c00000000001b28e8467c172cf671476a3a7c6,
                0x708fd09b7821c300000000000000fcda943520dd01a1af03,
                0xfd825c010c2e182ac78b4a2b8d3a8c31ad7009e001ce9142,
                0x1a352573e0c606c92900018e881000183483361e62576e,
                0x82080018da9c7f156a396f8408700099dfc0005735bfdd2]))
              (.leaf 9951 (packHex 0 [
                0x20,
                0x1b9ecc3991f78c59ec000692201000378d27409c0b7dcc6])))
            (.node
              (.leaf 9952 (packHex 0 [
                0x200000,
                0x1716395484d317f4d829028aef1f22eb43c1b888020,
                0x22f4bf43eedf4f4c4000028a18200022528a1915b1fb434]))
              (.leaf 9953 (packHex 0 [
                0x600000000001a2d92b171a38e022da417,
                0x880322635a44bb4fc8081b4100478228173f24b402100055,
                0xd8506000c0fa1b7b37135de381060005ffa25d34f6a119b4])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 9954 (packHex 0 [
                0x4000000000000004e5c928210fb14e04de90e04f80170,
                0x3c602000d22e12ab4b203008c102000388e7279ea96d6ca6]))
              (.leaf 9955 (packHex 0 [
                0x200000,
                0x58fbe6d5f554ac5af46b0610e40fa809badc7020,
                0x87e6d605d1ee2e18000010618200020e88071cd0f3aabc])))
            (.node
              (.leaf 9956 0x37a0305bb646ab6ae)
              (.leaf 9957 (packHex 0 [
                0x200000,
                0x7e6fb51c61e4f0ab75517070ca0d5c0779787020,
                0x5f160bca2695696ec40000e418200023c9fce5e676126d6]))))
          (.node
            (.node
              (.leaf 9958 0x4afa5a826e938cd88)
              (.leaf 9959 (packHex 0 [
                0x8000000000000769cc91087f,
                0x218f50e06fef879087e0591bc3810006c2a6a1fa8faa1e4a])))
            (.node
              (.leaf 9960 (packHex 0 [
                0x1c00000000005,
                0x50472c1614e9e5f67ae677d4c810c4b105f0e20300000000,
                0x1d83d118515ba1d636849a1831601a3621828000000,
                0xa45b4eb2664c9585e65980c60029f7142001f06,
                0xe4242f1ec25e7f0002198810005dfcd6e0c6167118200001,
                0xac30800581c6fb297bfa840a4087000ab4a11acefd0f0f8a]))
              (.leaf 9961 0x13280741787ffeb342))))
        (.node
          (.node
            (.node
              (.leaf 9962 (packHex 0 [
                0x40000000000000003e2a72529a5f80bc7181204140108,
                0x9c5020017d48329aa23266ec4102000ab354dc99793c2ae0]))
              (.leaf 9963 (packHex 0 [
                0x42df2e9cf4609ce05455402440064,
                0x44502000fb9ee5aa6af10b3a410200022e2fde95f2278654])))
            (.node
              (.leaf 9964 (packHex 0 [
                0x8000000000000169433cca32,
                0xcab7a57fec986506a603b50e381000bd5127c80535db588]))
              (.leaf 9965 0x30005b66a8caa3046c666)))
          (.node
            (.node
              (.leaf 9966 (packHex 0 [
                0x4000000000000013f9cf5526eb7efb8109bbe0ac00533,
                0xdc602002ff9587dc4f6956f2c102003f70ae76b87f3cc786]))
              (.leaf 9967 0x4c33fcd3cbecfc57a))
            (.node
              (.leaf 9968 (packHex 0 [
                0x600000000000038e89c713411c1ba,
                0x68dedf0e1d02050147dd0e08096dd57386a121de0b400016,
                0xa040200050a1be7995d644ee4083000644f3d7d3a01abd36]))
              (.leaf 9969 0x544df0e9ffe74dc9e)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 9970 0x134eb6d0b8494c076a)
              (.leaf 9971 0x2e3719a0f6d4fd58c))
            (.node
              (.leaf 9972 (packHex 0 [
                0x800000000047aab7b1b36a53,
                0xd6935100c2fe8db139a1674c64010005808e68346a9f7156]))
              (.leaf 9973 0x10005efe870bc89b5325a)))
          (.node
            (.node
              (.leaf 9974 0xa9fcbb9d4f1abf7b8)
              (.leaf 9975 (packHex 0 [
                0x180000000000,
                0x2ba17c2ae2dacdde7b4d492dc48056f0432f91c28000000,
                0x3db90531e73a2b2ede0c6813e005bf218200d748,
                0x191065d09a2f920003ee880c008f4018f756a54e1b400002,
                0xb0306000a0687d78b492bc46408600099acc8beaa89d0be6])))
            (.node
              (.leaf 9976 (packHex 0 [
                0x800000000000a05b8a7f9ceb,
                0x7cca1f81b3d28ce11fa136e8a3810002dc88bf37b1bf1514]))
              (.leaf 9977 0x64286ab71e5a49e3a))))
        (.node
          (.node
            (.node
              (.leaf 9978 (packHex 0 [
                0x10ecbe,
                0x56f9ad0fa9994ce00fa00272828100059ae6b1c917568066]))
              (.leaf 9979 0x38492082a28ebe7ca))
            (.node
              (.leaf 9980 (packHex 0 [
                0x180000000000,
                0x7893d5e3836f6f91c1fdef73c57071a0690581c28000000,
                0xed3221e83f3d1ce91e1a5818d008569182006728,
                0x4ee6f0951d3f0500054b880c00aa843ab9d1a49392680003,
                0x5c306001c7848dd5f0ed041140860008161ed88d14170cfa]))
              (.leaf 9981 0x10002f7c272775c5bef1e)))
          (.node
            (.node
              (.leaf 9982 (packHex 0 [
                0x11e505,
                0x6778a319e5f8ebe010200293a2810009b245ee6b2950b906]))
              (.leaf 9983 (packHex 0 [
                0x800000000000025d25315e9f,
                0x699895fcb26986a071a04224238100023fc3d2e9678580de])))
            (.node
              (.leaf 9984 (packHex 0 [
                0x6000000000005ac9588b4392fc023007e,
                0xdc7f1a625242909ac7081c0c7eac33551f4d778c01a00039,
                0x105060011402b1ec11857fcc4106000719ef0fe7cfc11096]))
              (.leaf 9985 0x2447ea048797f43a6))))))

/-- Kernel-checked Algorithm 1 certificate for `9922 ≤ b ≤ 9985`. -/
theorem certChunk_155_ok : ∃ node : CertNode, verifyNode node 9922 9985 = true :=
  ⟨certChunk_155, by decide⟩

private def certChunk_156 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.leaf 9986 (packHex 0 [
            0x20,
            0x2f9d0980b815395071800129a20100035e38859f6ddb4ca6]))
          (.leaf 9987 (packHex 0 [
            0x136c8f,
            0x9717c7aacae21120144003bfa281000d522f172ac83b4188])))
        (.node
          (.leaf 9988 0x503fedb36bdb15f70)
          (.leaf 9989 0x10002fc9f09b7f13f7ab6)))
      (.node
        (.node
          (.leaf 9990 (packHex 0 [
            0x140000000000,
            0x148f33b0949e252b8c3a436418d80d3ec0c1176f5b1c8e,
            0x9953b8a681804b800d5a0a0c000f0523bf71c45da8d00006,
            0xb8306006de1fe24b12fa3257c1050003a45950a3b162c74a]))
          (.leaf 9991 (packHex 0 [
            0x20,
            0x724ba0be377f1401dc000b8820100031d3c6494c7a8cbb8])))
        (.node
          (.leaf 9992 (packHex 0 [
            0xa0000000000003,
            0x9fde59a6775b9522a095d821c41f101336f0e1264fc769a6,
            0xf9e27da0cf805a8011fb0a0c005cf7257d6c5bf5a5b00008,
            0x68306003d9f10cdc36c4daf281050004f5e3b4fa180d417a]))
          (.leaf 9993 0xc7e55060d907baa90))))
    (.node
      (.node
        (.node
          (.leaf 9994 0x35208efb80964d572)
          (.leaf 9995 (packHex 0 [
            0xa0000000000013b0de152840787f7f,
            0x6eba30a27831c02a1090e10000000000000000709e968e32,
            0x2ec41a04c3c0838021a78a0c0072a382f2f538c77c60000d,
            0x744060019402df9cad5e366641050002ab45ee7331fd4e26])))
        (.node
          (.leaf 9996 (packHex 0 [
            0x1400000000000818e1b91cceeb7472d,
            0xf3082b62e83e303d04d0e200000000000000006cec719283,
            0xf0080b8432c09d802d518c1800c48f3ec08fc77dd8d80010,
            0xd440c002616cbca59c19e4ccc10a000845928e4ac8f52722]))
          (.leaf 9997 0x10004392be7f045367926)))
      (.node
        (.node
          (.leaf 9998 (packHex 0 [
            0x20,
            0x34e20a8188d36d6cdcc6e5822500e46a181,
            0x81c82db0e019f5734359000435080800ad669fecc833c17e,
            0x98204000be8610d22153b661c084000248ef79dae2e3f1f8]))
          (.leaf 9999 (packHex 0 [
            0x2400000000004471d2e3ce17,
            0x8d3bdaf8bc34ec758ac70d261b204000000000000054b80b,
            0xad0fe451a8efefd8586e0778047f32387000000000000000,
            0xee241aa419462b4d80583029600c4da306235810227b4dec,
            0xf5c67400e40021a82850025c6b049c6d211a24e0002e0102,
            0x80058c4070e56588753300003e86140025773a6181f83818,
            0x1020a0018013dc8d284da0aac089000867289ed32e1583b6])))
        (.leaf 10000 0)))

/-- Kernel-checked Algorithm 1 certificate for `9986 ≤ b ≤ 10000`. -/
theorem certChunk_156_ok : ∃ node : CertNode, verifyNode node 9986 10000 = true :=
  ⟨certChunk_156, by decide⟩

end Papers.arxiv_2406_06191
