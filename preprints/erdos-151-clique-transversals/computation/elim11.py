from rimplus import *
import sys,time
def run(t,file):
    g=[tuple(s) for s in json.load(open('links11_%d.json'%t))]
    done=passed=0
    start=time.time()
    for line in open(file):
        j,w=json.loads(line)
        if fast(g[j],tuple(w),2):
            print(j,w,flush=True)
            passed+=1
        done+=1
        if done%128==0:print('progress',done,passed,round(time.time()-start),flush=True)
        if done%16==0:bad.cache_clear()
    print('total',done,passed,round(time.time()-start),flush=True)
if __name__=='__main__':run(34,'res11_34.jsonl')
