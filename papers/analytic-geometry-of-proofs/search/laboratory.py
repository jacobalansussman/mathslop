"""Reference instances and an independent comparison on all inputs."""
from collections import Counter
from functools import cache
from itertools import product
from learner import contract, require

MASKS = ((7665,27904,65043),(4320,63496,11873))


@cache
def rule(bit,x,y):
    pairs = sum(y << (4*i) for i in range(4) if x & (1<<i))
    return (x & y & 8) | sum(((mask & pairs).bit_count()&1)<<j
                             for j,mask in enumerate(MASKS[bit]))


def perturbations(H, rng):
    """45 free bits per interior level. Each coefficient mask kills (10,10)."""
    def one():
        a = rng.getrandbits(15)
        return a | (((a & 0xA0A0).bit_count() & 1) << 15)
    return {h: tuple(one() for _ in range(3)) for h in range(4,H)}


def machine(H, orientation=None, extra=0, output_map=(0,1,2,3), noise=None):
    """Orientation is a top-down string of length H-1 including heights 3 and 2."""
    if orientation is None:
        orientation='L'*(H-1)
    require(len(orientation)==H-1 and set(orientation)<=set('LR'))
    require(output_map[0]==0 and sorted(output_map)==[0,1,2,3])

    noise = noise or {}
    for h, masks in noise.items():
        require(4 <= h < H and len(masks)==3)
        require(all(0<=m<65536 and (m & 0xA0A0).bit_count()%2==0 for m in masks))

    def transition(h,b,x,y):
        if h>=2 and orientation[H-h]=='R':
            x,y=y,x
        z=rule(b,x,y)
        if h==3 and extra and b and x&4 and y&4:
            z^=7
        if b and h in noise:
            pairs = sum(y << (4*i) for i in range(4) if x & (1<<i))
            z ^= sum(((m & pairs).bit_count()&1)<<j for j,m in enumerate(noise[h]))
        if h==H:
            return output_map[z&3]
        return z
    return transition


def oracle(H, transition):
    @cache
    def at(h,w):
        if h==0:
            require(not w)
            return 8
        x,y=(at(h-1,frozenset(p[1:] for p in w if p.startswith(s))) for s in 'LR')
        return transition(h,int('' in w),x,y)
    return lambda w:at(H,w)


def verify(H,transition,layers,count=False):
    """No random testing. Propagate all pairs from identical inputs."""
    states={(transition(1,b,8,8),1<<b):1 for b in (0,1)}
    widths=[len(states)]
    for h in range(2,H+1):
        nxt=Counter()
        for b,(x,u),(y,v) in product((0,1),states,states):
            key=(transition(h,b,x,y),contract(layers[h],b,u,v))
            if count:
                nxt[key]+=states[x,u]*states[y,v]
            else:
                nxt[key]=1
        states=nxt
        widths.append(len(states))
    require(all(x==z for x,z in states))
    if count:
        require(sum(states.values())==1<<((1<<H)-1))
    return widths, [states[i,i] if (i,i) in states else 0 for i in range(4)] if count else None
