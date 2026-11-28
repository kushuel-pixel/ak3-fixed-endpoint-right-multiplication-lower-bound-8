#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

constexpr int MAX_CUTS = 950;
constexpr int BLOCKS = (MAX_CUTS + 63) / 64;
constexpr int MAX_BANDS = 24;
struct Mask {
    std::array<uint64_t, BLOCKS> data{};
    void add(int i) { data[i / 64] |= uint64_t{1} << (i % 64); }
    bool has(int i) const { return (data[i / 64] >> (i % 64)) & 1; }
    bool overlaps(const Mask &b) const {
        for (int i=0;i<BLOCKS;++i) if (data[i] & b.data[i]) return true;
        return false;
    }
    Mask operator|(const Mask &b) const {
        Mask r;
        for (int i=0;i<BLOCKS;++i) r.data[i] = data[i] | b.data[i];
        return r;
    }
};
struct Letter { int type, exponent, phase, next, prev, face; };
struct Side { int start, end; };
struct Band {
    std::array<Side, 2> sides;
    std::vector<std::array<int, 2>> phases;
    int width, deficit;
    Mask mask;
};
struct Step { int side, corner; };
struct Region { std::array<Step,12> steps; int count; };
constexpr int pow4[3]{1,4,2};

struct Search {
    std::vector<Letter> word;
    std::vector<Band> bands;
    std::vector<std::vector<int>> positions;
    std::vector<std::vector<std::vector<int>>> pieces;
    std::array<std::vector<int>,MAX_CUTS> options;
    std::array<int,MAX_CUTS> at_start;
    // A start cut and the opposite end cut fix where an open rim can close.
    std::vector<std::vector<int>> closing;
    std::array<int,MAX_CUTS> boundary_order;
    std::array<int,2*MAX_BANDS> outgoing{};
    std::array<int,MAX_BANDS> picked{};
    std::array<int,10> whole{};
    uint64_t nodes=0, shapes=0, region_rejects=0, gap_rejects=0;
    int count, cap, cost, scale, holes, euler_cap;
    bool exact_edges = false;
    bool squares_only = false;
    int min_edges;
    static constexpr int NUM_PENALTIES=5;
    std::array<int,NUM_PENALTIES> penalty;
    using Costs=std::array<int64_t,NUM_PENALTIES>;
    std::vector<std::vector<std::vector<Costs>>> side_costs;
    std::array<Costs,10> whole_costs;
    static constexpr int64_t INF=(int64_t{1}<<50);

    void prepare() {
        at_start.fill(-1);
        closing.resize(count*count);
        int order=0;
        for (auto &row:positions) {
            int cut=row.front();
            for (int &entry:row) {
                entry=cut;
                boundary_order[cut]=order++;
                cut=word[cut].next;
            }
        }
        // Each future band contributes two sides. A side costs at least the
        // smallest deficit of any band with that interval. Adding a fixed
        // price per side gives several lower bounds for covering a run.
        penalty={0,scale/2,scale,scale*2,scale*4};
        std::vector<std::vector<bool>> widths(count);
        std::vector<std::vector<int64_t>> costs(count);
        for (int i=0;i<count;++i) {
            const auto size=positions[word[i].face].size()+1;
            widths[i].resize(size);
            costs[i].resize(size,INF);
        }
        for (int i=0;i<(int)bands.size();++i) {
            const auto &b=bands[i];
            if (b.deficit>cost) continue;
            for (int h=0;h<2;++h) {
                const auto first=b.sides[h], second=b.sides[1-h];
                closing[count*first.start+second.end].push_back(2*i+h);
            }
            for (auto side:b.sides) {
                costs[side.start][b.width]=std::min(costs[side.start][b.width],int64_t{b.deficit});
                widths[side.start][b.width]=true;
                auto cur=side.start;
                for (int j=0;j<b.width;++j) {
                    options[cur].push_back(i);
                    cur=word[cur].next;
                }
            }
        }
        for (auto &row:options) std::sort(row.begin(),row.end(),[&](int i,int j){
            if (bands[i].deficit != bands[j].deficit) return bands[i].deficit < bands[j].deficit;
            if (bands[i].width != bands[j].width) return bands[i].width > bands[j].width;
            return i < j;
        });
        for (int f=0;f<holes;++f) {
            int size=positions[f].size();
            pieces.emplace_back(size,std::vector<int>(size+1,999));
            auto &dp=pieces.back();
            Costs inf; inf.fill(INF);
            side_costs.emplace_back(size,std::vector<Costs>(size+1,inf));
            auto &mass=side_costs.back();
            whole_costs[f]=inf;
            whole[f]=999;
            for (int i=0;i<size;++i) { dp[i][0]=0; mass[i][0].fill(0); }
            for (int n=1;n<=size;++n)
                for (int i=0;i<size;++i)
                    for (int len=1;len<=n;++len)
                        if(widths[positions[f][i]][len]) {
                            int next=(i+len)%size;
                            dp[i][n]=std::min(dp[i][n],1+dp[next][n-len]);
                            auto c=costs[positions[f][i]][len];
                            for(int j=0;j<NUM_PENALTIES;++j)
                                mass[i][n][j]=std::min(mass[i][n][j],c+penalty[j]+mass[next][n-len][j]);
                        }
            for (int i=0;i<size;++i) {
                whole[f]=std::min(whole[f],dp[i][size]);
                for(int j=0;j<NUM_PENALTIES;++j) whole_costs[f][j]=std::min(whole_costs[f][j],mass[i][size][j]);
            }
        }
        std::cerr << "Minimum interval sides:";
        for(int i=0;i<holes;++i) std::cerr << ' ' << whole[i];
        std::cerr << '\n';
    }

    bool enough_sides(const Mask &used,int budget,int slack) const {
        Costs total{};
        auto add=[&](const Costs &costs) {
            for(int j=0;j<NUM_PENALTIES;++j) total[j]+=costs[j];
        };
        int need=0;
        for (int f=0;f<holes;++f) {
            const auto &row=positions[f]; const int n=row.size();
            if (!n) continue;
            int start=0;
            while (start<n && !used.has(row[start])) ++start;
            if (start==n) {
                need+=whole[f]; add(whole_costs[f]);
            } else {
                int gap=0, gap_start=0;
                for(int k=1;k<=n;++k) {
                    int i=(start+k)%n;
                    if(used.has(row[i])) {
                        if(gap) {
                            need+=pieces[f][gap_start][gap];
                            add(side_costs[f][gap_start][gap]);
                        }
                        gap=0;
                    } else {
                        if(!gap) gap_start=i;
                        ++gap;
                    }
                }
            }
            if (need>budget) return false;
            for(int j=0;j<NUM_PENALTIES;++j)
                if(total[j]>int64_t{2}*slack+int64_t{penalty[j]}*budget) return false;
        }
        return true;
    }

    std::array<uint32_t,3> products(const Region &r, const unsigned char *domain) const {
        const auto first=word[r.steps[0].corner];
        const int modulus=first.type ? 7 : 5;
        std::array<uint32_t,3> seen{}, next{};
        seen[0]=1;
        // Accumulate arc phase followed by the corner in the actual vertex group.
        for(int j=0;j<r.count;++j) {
            const auto step=r.steps[j]; const auto letter=word[step.corner];
            if (letter.type != first.type) return {};
            const auto &ph=bands[picked[step.side/2]].phases;
            next.fill(0);
            for(unsigned k=0;k<ph.size();++k) if (domain[step.side/2] & (1u<<k)) {
                const int kphase=ph[k][step.side%2];
                for(int phase=0;phase<3;++phase) if (seen[phase]) {
                    const int p=(phase+kphase)%3;
                    const int a=(letter.exponent*(first.type ? pow4[p] : 1))%modulus;
                    const uint32_t values=seen[phase];
                    const uint32_t mask= (1u<<modulus)-1;
                    next[(p+letter.phase)%3] |= ((values << a) | (values >> (modulus-a))) & mask;
                }
            }
            seen=next;
        }
        return seen;
    }


    bool disk_check(const Region &r, const unsigned char *domain) const {
        return products(r,domain)[0]&1;
    }

    bool annulus_check(const Region &first, const Region &second, const unsigned char *domain) const {
        const int a=word[first.steps[0].corner].type, b=word[second.steps[0].corner].type;
        const auto u=products(first,domain), v=products(second,domain);
        // Necessary conditions from conjugacy in the amalgam of the vertex groups.
        for(int phase=0;phase<3;++phase) {
            const uint32_t l=u[phase], r=v[(3-phase)%3];
            if(a==0 && b==0) {
                for(int j=0;j<5;++j) if((l&(1u<<j)) && (r&(1u<<((5-j)%5)))) return true;
            } else if(a!=b) {
                if((a ? (phase ? l!=0 : (l&1)!=0) : (l&1)!=0) &&
                   (b ? (phase ? r!=0 : (r&1)!=0) : (r&1)!=0)) return true;
            } else if(phase) {
                if(l && r) return true;
            } else {
                for(int j=0;j<7;++j) if(l&(1u<<j))
                    for(int k:pow4) if(r&(1u<<((7-j*k%7)%7))) return true;
            }
        }
        return false;
    }

    std::array<int,10> partition(int depth) const {
        std::array<int,10> labels{0,1,2,3,4,5,6,7,8,9};
        for(int i=0;i<depth;++i) {
            const auto &sides=bands[picked[i]].sides;
            const int a=labels[word[sides[0].start].face],b=labels[word[sides[1].start].face];
            if(a!=b) for(int &c:labels) if(c==a)c=b;
        }
        return labels;
    }

    bool phase_assign(int depth, const std::vector<Region> &disks,
                      const std::vector<std::array<Region,2>> &annuli,
                      unsigned char *domain, int from) {
        while (from<depth && std::has_single_bit((unsigned)domain[from])) ++from;
        if(from==depth) return true;
        const unsigned char opts=domain[from];
        for(int i=0;i<3;++i) if(opts&(1u<<i)) {
            domain[from]=1u<<i;
            bool good=true;
            for(const auto &r:disks) if(!disk_check(r,domain)) {good=false;break;}
            if(good) for(const auto &a:annuli) if(!annulus_check(a[0],a[1],domain)) {good=false;break;}
            if(good && phase_assign(depth,disks,annuli,domain,from+1)) return true;
        }
        domain[from]=opts;
        return false;
    }

    bool group_regions(int depth, const std::vector<Region> &rims, int pos, uint64_t taken,
                       const std::array<int,10> &components, std::vector<Region> &disks,
                       std::vector<std::array<Region,2>> &annuli, unsigned char *domain, int count) {
        if(pos==(int)rims.size()) {
            if((int)annuli.size()!=count) return false;
            ++shapes;
            return phase_assign(depth,disks,annuli,domain,0);
        }
        if(taken&(uint64_t{1}<<pos))
            return group_regions(depth,rims,pos+1,taken,components,disks,annuli,domain,count);
        const auto &r=rims[pos];
        if(r.count>=3 && disk_check(r,domain)) {
            disks.push_back(r);
            if(group_regions(depth,rims,pos+1,taken,components,disks,annuli,domain,count)) return true;
            disks.pop_back();
        }
        if((int)annuli.size()==count || r.count>=euler_cap-depth) return false;
        const int a=components[word[r.steps[0].corner].face];
        for(int j=pos+1;j<(int)rims.size();++j) {
            const auto &s=rims[j];
            if((taken&(uint64_t{1}<<j)) || r.count+s.count>euler_cap-depth) continue;
            const int b=components[word[s.steps[0].corner].face];
            if(a==b || !annulus_check(r,s,domain)) continue;
            auto next=components;
            for(int &x:next) if(x==a) x=b;
            annuli.push_back({r,s});
            if(group_regions(depth,rims,pos+1,taken|(uint64_t{1}<<j),next,disks,annuli,domain,count)) return true;
            annuli.pop_back();
        }
        return false;
    }

    // Thicken the selected bands and the boundary disks, and count rims.
    bool planar(int depth) const {
        std::array<int,2*MAX_BANDS> sigma{}, ordering{};
        std::array<int,10> first,last;
        first.fill(-1);last.fill(-1);
        auto start=[&](int half){return bands[picked[half/2]].sides[half%2].start;};
        for(int i=0;i<2*depth;++i)ordering[i]=i;
        std::sort(ordering.begin(),ordering.begin()+2*depth,[&](int a,int b){
            return boundary_order[start(a)]<boundary_order[start(b)];
        });
        for(int i=0;i<2*depth;++i) {
            const int h=ordering[i],vertex=word[start(h)].face;
            if(first[vertex]<0)first[vertex]=h;
            else sigma[last[vertex]]=h;
            last[vertex]=h;
        }
        int rims=0,components=0;
        const auto p=partition(depth);
        for(int i=0;i<holes;++i) {
            if(first[i]<0)++rims;
            else sigma[last[i]]=first[i];
            if(std::find(p.begin(),p.begin()+i,p[i])==p.begin()+i)++components;
        }
        uint64_t seen=0;
        for(int h=0;h<2*depth;++h) if(!(seen&(uint64_t{1}<<h))) {
            ++rims;
            int x=h;
            do {
                seen|=uint64_t{1}<<x;
                x=sigma[x^1];
            }while(x!=h);
        }
        return rims==depth-holes+2*components;
    }

    int closing_phases(const Region &path, const unsigned char *domain, int corner) const {
        const auto c=word[corner];
        const auto product=products(path,domain);
        const int modulus=c.type ? 7 : 5;
        const int shift=(3-c.phase)%3;
        const int e=(modulus-c.exponent*(c.type ? pow4[shift] : 1)%modulus)%modulus;
        int mask=0;
        for(int p=0;p<3;++p)
            if(product[p] & (1u<<e)) mask|=1u<<((shift+3-p)%3);
        return mask;
    }

    bool can_close(const Region &path, const unsigned char *domain, const Mask &used,
                   int start, int finish, int slack) const {
        const auto &candidates=closing[count*start+finish];
        if(candidates.empty()) return false;
        const int phase_mask=closing_phases(path,domain,finish);
        if(!phase_mask) return false;
        for(int k:candidates) {
            const auto &b=bands[k/2];
            if(b.deficit>slack || used.overlaps(b.mask)) continue;
            for(const auto &p:b.phases) if(phase_mask&(1u<<p[k%2])) return true;
        }
        return false;
    }

    bool consistent(int depth, int slack, bool full, const Mask &used, int &preferred, int &forced) {
        std::array<Region,2*MAX_BANDS> rims;
        unsigned char domain[MAX_BANDS];
        uint64_t incoming=0, seen=0;
        for(int h=0;h<2*depth;++h) {
            const auto side=bands[picked[h/2]].sides[1-h%2];
            outgoing[h]=at_start[word[side.end].next];
            if(outgoing[h]>=0) incoming|=uint64_t{1}<<outgoing[h];
        }
        for(int i=0;i<depth;++i) domain[i]=(1u<<bands[picked[i]].phases.size())-1;
        // At deficit at most five, a non-disk region can only be an annulus.
        const int cap_excess = exact_edges ? euler_cap-cap : (slack>=scale ? 1 : 0);
        const int max_rim = squares_only ? 4 : cap_excess+3;
        int excess=0, longest=0, n_rims=0, short_count=0, short_total=0;
        int open_preferred=-1, direct_preferred=-1, direct_forced=-1;
        int square_start=-1, square_end=-1;
        preferred=forced=-1;
        for(int h=0;h<2*depth;++h) if (!(incoming&(uint64_t{1}<<h))) {
            Region path;
            path.count=0;
            int cur=h;
            while(cur>=0) {
                const int corner=bands[picked[cur/2]].sides[1-cur%2].end;
                if(path.count>=max_rim-1) return false;
                path.steps[path.count++]={cur,corner};
                seen|=uint64_t{1}<<cur;
                cur=outgoing[cur];
            }
            if(path.count<2) continue;
            const int start=word[path.steps[path.count-1].corner].next;
            const int finish=word[bands[picked[h/2]].sides[h%2].start].prev;
            // Each open run needs a new end before the next selected run.
            // If the run could be alone on a disk, a legal one-end closure
            // is needed to attain the lower bound of length minus two.
            const bool direct=can_close(path,domain,used,start,finish,slack);
            if(squares_only && path.count==3) {
                if(!direct) return false;
                square_start=start;
                square_end=finish;
            }
            excess+=path.count-(direct ? 2 : 1);
            if(excess>cap_excess) return false;
            if(direct) {
                direct_preferred=start;
                direct_forced=finish;
            }
            if(path.count>longest) {
                longest=path.count;
                open_preferred=start;
            }
        }
        for(int h=0;h<2*depth;++h) if (!(seen&(uint64_t{1}<<h))) {
            auto &r=rims[n_rims++];
            int cur=h, steps=0;
            do {
                const int corner=bands[picked[cur/2]].sides[1-cur%2].end;
                if(steps<12) r.steps[steps]={cur,corner};
                ++steps;
                seen|=uint64_t{1}<<cur;
                cur=outgoing[cur];
            } while(cur!=h);
            if(steps>max_rim) return false;
            r.count=steps;
            if(steps>=3 && disk_check(r,domain)) {
                excess+=steps-3;
            } else {
                // A closed rim which is not a disk must have an annular partner.
                if(squares_only || steps>=cap_excess || ++short_count>4) return false;
                short_total+=steps;
            }
            if(excess+short_total+(short_count%2)>cap_excess) return false;
        }
        excess+=short_total+(short_count%2);
        if(!full) {
            preferred=open_preferred;
            if(excess==cap_excess && direct_preferred>=0) {
                preferred=direct_preferred;
                forced=direct_forced;
            }
            if(square_start>=0) {
                preferred=square_start;
                forced=square_end;
            }
            return true;
        }
        const auto labels=partition(depth);
        int components=0;
        for(int i=0;i<holes;++i)
            if(std::find(labels.begin(),labels.begin()+i,labels[i])==labels.begin()+i) ++components;
        const int deficit=euler_cap-depth;
        const int max_components = squares_only ? 1 : 1+deficit/2;
        if(components<1 || components>max_components || n_rims!=depth-holes+2*components) return false;
        std::vector<Region> disks;
        std::vector<std::array<Region,2>> annuli;
        return group_regions(depth,{rims.begin(),rims.begin()+n_rims},0,0,labels,disks,annuli,domain,components-1);
    }

    bool draw(Mask used,int left,int depth,int slack,int preferred=-1,int forced=-1) {
        ++nodes;
        if (!(nodes%1000000)) std::cerr << "nodes " << nodes << " shapes " << shapes << " depth " << depth << '\n';
        if(!left) {
            if (exact_edges ? (depth != cap || slack != 0) :
                (depth < min_edges || slack < (euler_cap-depth)*scale)) return false;
            int unused1,unused2;
            if(consistent(depth,slack,true,used,unused1,unused2)) {
                for(int i=0;i<depth;++i) {
                    const auto &b=bands[picked[i]];
                    std::cout<<b.sides[0].start<<':'<<b.sides[1].start<<':'<<b.width<<' ';
                }
                std::cout<<std::endl;
                return true;
            }
            return false;
        }
        if(depth==cap || !enough_sides(used,2*(cap-depth),slack)) {++gap_rejects;return false;}
        std::vector<int> best;
        int bound=INT32_MAX;
        // Prefer closing a disk if an open path has exhausted the Euler budget.
        if(forced>=0) {
            bound=0;
            for(int k:closing[count*preferred+forced]) {
                const auto &b=bands[k/2];
                if(b.deficit<=slack && !used.overlaps(b.mask)) best.push_back(k/2);
            }
        } else {
            // First consider free cuts on either end of a covered run.
            for(int x=0;x<count;++x) {
                if(used.has(x) || (preferred>=0 && x!=preferred)) continue;
                if(depth && !(used.has(word[x].next) || used.has(word[x].prev))) continue;
                std::vector<int> list;
                for(int id:options[x]) {
                    const auto &b=bands[id];
                    if(b.deficit>slack) break;
                    if(!used.overlaps(b.mask)) {
                        list.push_back(id);
                        if((int)list.size()>=bound) break;
                    }
                }
                if((int)list.size()<bound) {
                    best=std::move(list);
                    bound=best.size();
                    if(!bound) return false;
                }
            }
        }
        // Entire free faces can remain after all runs have been completed.
        if(bound==INT32_MAX) {
            int x=0;
            while(used.has(x)) ++x;
            for(int id:options[x]) {
                const auto &b=bands[id];
                if(b.deficit>slack) break;
                if(!used.overlaps(b.mask)) best.push_back(id);
            }
        }
        for(int id:best) {
            auto &b=bands[id];
            picked[depth]=id;
            at_start[b.sides[0].start]=2*depth;
            at_start[b.sides[1].start]=2*depth+1;
            const int next_slack=slack-b.deficit;
            int next_preferred,next_forced;
            const auto next_used=used|b.mask;
            if(consistent(depth+1,next_slack,false,next_used,next_preferred,next_forced) &&
               (depth<2 || planar(depth+1))) {
                if(draw(next_used,left-2*b.width,depth+1,next_slack,next_preferred,next_forced)) return true;
            } else ++region_rejects;
            at_start[b.sides[0].start]=at_start[b.sides[1].start]=-1;
        }
        return false;
    }
};

int main(int argc,char **argv) {
    Search s;
    int n_options;
    std::cin>>s.holes>>s.count>>n_options>>s.scale>>s.cost;
    s.euler_cap=3*(s.holes-2);
    if (!std::cin || s.holes<6 || s.holes>10 || s.count < 0 || s.count > MAX_CUTS || n_options < 0 || s.scale <= 0 ||
        s.cost < 0) return 1;
    s.squares_only = argc == 3 && std::string(argv[2]) == "--squares";
    s.exact_edges = argc == 2 || s.squares_only;
    if (!s.exact_edges && (argc != 1 || s.cost >= 2*s.scale)) return 1;
    s.min_edges = s.euler_cap - s.cost/s.scale;
    s.cap = s.exact_edges ? std::stoi(argv[1]) : s.euler_cap;
    if (s.cap < s.min_edges || s.cap > s.euler_cap || s.euler_cap-s.cap>5) return 1;
    s.cost -= (s.euler_cap-s.cap)*s.scale;
    s.positions.resize(s.holes);s.word.resize(s.count);
    for(int i=0;i<s.count;++i) {
        auto &a=s.word[i];
        std::cin>>a.type>>a.exponent>>a.phase>>a.next>>a.prev>>a.face;
        s.positions[a.face].push_back(i);
    }
    for (const auto &row:s.positions) if (row.empty()) return 1;
    for(int i=0;i<n_options;++i) {
        Band b;
        int nphase;
        std::cin>>b.sides[0].start>>b.sides[1].start>>b.width>>b.deficit>>nphase;
        if (!std::cin || nphase < 1 || nphase > 3) return 1;
        for(int j=0;j<nphase;++j) {
            std::array<int,2> p;
            std::cin>>p[0]>>p[1];
            b.phases.push_back(p);
        }
        for(auto &side:b.sides) {
            int x=side.start;
            for(int j=1;j<b.width;++j) { b.mask.add(x);x=s.word[x].next; }
            b.mask.add(x);side.end=x;
        }
        s.bands.push_back(std::move(b));
    }
    if (!std::cin) return 1;
    s.prepare();
    bool found=s.draw({},s.count,0,s.cost);
    std::cout<<(found?"possible":"excluded")<<" nodes "<<s.nodes<<" shapes "<<s.shapes
      <<" regions "<<s.region_rejects<<" gaps "<<s.gap_rejects<<std::endl;
}
