from fontTools.ttLib import TTFont
from fontTools.varLib.instancer import instantiateVariableFont
from fontTools import subset
from pathlib import Path
import os
fonts = Path(os.getenv('MATH_FONT_DIR', Path(os.getenv('WINDIR', 'C:/Windows')) / 'Fonts'))
import sys
base=Path(__file__).resolve().parent
for file,weight in [('NotoSerifSC-VF.ttf',445),('NotoSansSC-VF.ttf',650)]:
    f=TTFont(str(fonts / file),recalcTimestamp=False)
    s=(base / 'longbook137.py').read_text(encoding='utf-8')
    for p in base.glob('*.py'):
        s+='\n'+p.read_text(encoding='utf-8')
    opt=subset.Options()
    opt.layout_features=[]
    sub=subset.Subsetter(options=opt)
    sub.populate(text=s+''.join(chr(i) for i in range(32,255))+'—、，。：；（）《》“”‘’·…【】〈〉？→≤≥πŐő')
    sub.subset(f)
    instantiateVariableFont(f,{'wght':weight},inplace=True)
    f.save(base/f'Noto{weight}.ttf')
    print(weight,len(f.getBestCmap()))
