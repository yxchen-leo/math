"""Low-memory variant of the linker.

The ordinary cuts are between complete, consecutive sections inside
a fixed namespace. Close the two namespaces, import the previous part,
then reopen the same two namespaces. Previously private auxiliary
declarations of the exported parts need to stay visible to later parts.
Only one finite check needs finer granularity. We factor its 28 original
kernel computations into small named lemmas and apply those lemmas at
the same leaves. Their source is pinned by an additional digest. Neither the
finite statement nor the kernel evaluation tactic is weakened.
"""
import re

# Line numbers apply after proof_inputs.modules adds the namespace and imports.
CUTS = {
    2: ("C1", 2370, 3282, 4221, 5188, 6117, 7082, 8053, 8977, 9872),
    3: ("Chamber1", 1774, 2688, 3599, 4556, 5479, 6470, 7431, 8365),
    4: ("Chamber1", 1774, 2688, 3599, 4546, 5524, 6471, 7436),
    5: ("Chamber2", 2393, 4782, 7282),
    6: ("Chamber3", 2412, 3352, 4250, 5217, 6121, 7012, 7986, 8360,
        8456, 8543, 8630, 8784, 9092, 9188),
    7: ("C4", 936, 1451, 1978, 2487, 2955, 3430, 3975, 4471, 4977, 5486,
        6016, 6555, 7137, 7228, 7451, 7695, 7940, 8206, 8728, 9302, 9808, 9967),
    8: ("Chamber2", 2252, 4481, 6725),
    9: ("Chamber4", 1646, 3398, 5021),
}


def partition(files):
    out = {}
    for tag, text in files.items():
        match = re.fullmatch(r"DyadicProof([2-9])",tag)
        if not match:
            out[tag] = text
            continue
        room, *cuts = CUTS[int(match[1])]
        data = text.splitlines(keepends=True)
        start, prefix = 0, ""
        for i,cut in enumerate(cuts,1):
            if data[cut-1].strip()!="end" or data[cut].strip()!="section":
                raise ValueError("cut not between sections in "+tag)
            part = tag+"Block"+str(i)
            chunk = "".join(data[start:cut])
            chunk = re.sub(r"\bprivate (?=(?:lemma|theorem|def|abbrev|noncomputable)\b)", "", chunk)
            out[part] = prefix+chunk+"end "+room+"\nend "+tag+"\n"
            # These two chambers take finite intervals of integers.
            intervals = ("import Mathlib.Data.Int.Interval\n"
                         if tag in ("DyadicProof6", "DyadicProof7") and i == 1 else "")
            prefix = "import "+part+"\n"+intervals+"namespace "+tag+"\nnamespace "+room+"\n"
            start = cut
        out[tag] = prefix+"".join(data[start:])
    # The reduced import list must include the source of Nat.land_bit.
    for name, body in out.items():
        if "Nat.land_bit" in body:
            out[name] = "import Mathlib.Data.Nat.Bitwise\n" + body
    return split_caps(out)


def split_caps(files):
    tag = 'DyadicProof7Block14'
    if tag not in files:
        return files
    import hashlib
    text = files[tag]
    if hashlib.sha256(text.encode()).hexdigest() != '617e0f0a228eccd5e3f2ddb7896b729993266539ea30d0db0ada73710e024855':
        raise ValueError('unrecognized finite cap block')
    before = text[:text.index('set_option maxRecDepth')]
    after = text[text.index('end Grid.Room.Run.Horizontal.High'):]
    insert = {}
    last = 'DyadicCapsSetup'
    entry = ('namespace DyadicProof7\nnamespace C4\nsection\n'
             'namespace Grid.Room.Run.Horizontal.High\n'
             'open Src.Seed Src.Rim\n')
    exit = ('end Grid.Room.Run.Horizontal.High\nend\nend C4\nend DyadicProof7\n')
    insert[last] = before + exit
    options = ('set_option maxRecDepth 100000 in\n'
               'set_option maxHeartbeats 2000000 in\n')
    entries = {False: [], True: []}
    paired = {False: [], True: []}
    for h, v in [(4, False), (8, False), (16, False), (16, True)]:
        cases = []
        for a, b in [(a, 1) for a in range(-4, 2)] + [(-1, -1)]:
            label = 'Check' + str(h) + ('V' if v else 'S') + str(len(cases))
            (paired if b == -1 else entries)[v].append(label)
            cases.append(options + 'lemma ' + label +
                         ' : (run (trimmed ' + str(h) + ' ' + str(v).lower() +
                         ' (' + str(a) + ') (' + str(b) + ')) ' + str(2*h+2) +
                         ').live=∅ := by\n  apply capNative\n  decide +kernel\n')
        width = 7 if h < 16 else 2
        for start in range(0, len(cases), width):
            mod = 'DyadicCaps' + str(h) + ('V' if v else 'S') + 'Chunk' + str(start)
            insert[mod] = ('import ' + last + '\n' + entry +
                           ''.join(cases[start:start + width]) + exit)
            last = mod
    def apply_in_order(names):
        # interval_cases gives the integers in increasing order.
        return "".join("\n      · exact " + n for n in names)
    proof = f"""lemma finiteCaps:FiniteCaps where
  straight j lo hi a b ok := by
    apply capSplit _ _ a b ok
    · intro z zl zr
      interval_cases j <;> interval_cases z{apply_in_order(entries[False])}
    · interval_cases j{apply_in_order(paired[False])}
  vee a b ok := by
    apply capSplit _ _ a b ok
    · intro z zl zr
      interval_cases z{apply_in_order(entries[True])}
    · exact {paired[True][0]}
"""
    insert[tag] = 'import ' + last + '\n' + entry + options + proof + after
    new = {}
    for k, body in files.items():
        if k == tag:
            new.update(insert)
        else:
            new[k] = body
    return new
